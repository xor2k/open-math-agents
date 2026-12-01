import OMAStatements.S_mo_243065

namespace OMA.S_mo_243065

private def wordParity {n : ℕ} (w : Word n) : ℕ :=
  (w.map Fin.val).sum % 2

private theorem comm_preserves_parity {n : ℕ} {x y : Word n} (h : Comm x y) :
    wordParity x = wordParity y := by
  obtain ⟨l, r, i, j, _, rfl, rfl⟩ := h
  simp only [wordParity, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

private theorem triple_changes_parity {n : ℕ} {x y : Word n} (h : Triple x y) :
    wordParity x ≠ wordParity y := by
  obtain ⟨l, r, i, j, hij, rfl, rfl⟩ := h
  simp only [wordParity, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

private theorem comm_closure_preserves_parity {n : ℕ} {x y : Word n}
    (h : Relation.EqvGen Comm x y) : wordParity x = wordParity y := by
  induction h with
  | rel _ _ h => exact comm_preserves_parity h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def color {n : ℕ} {b : Word n} (v : V b) : ℕ :=
  Quotient.lift (s := commSetoid b) (fun x : H b => wordParity x.val)
    (fun _ _ h => comm_closure_preserves_parity h) v

private theorem color_lt_two {n : ℕ} {b : Word n} (v : V b) : color v < 2 := by
  induction v using Quotient.inductionOn with
  | _ x => exact Nat.mod_lt _ (by decide)

private theorem edge_changes_color {n : ℕ} {b : Word n} {u v : V b} (h : Edge u v) :
    color u ≠ color v := by
  obtain ⟨x, y, rfl, rfl, h | h⟩ := h
  · exact triple_changes_parity h
  · exact (triple_changes_parity h).symm

private noncomputable def colorSign {n : ℕ} {b : Word n} (v : V b) : ℝ :=
  if color v = 0 then 1 else -1

private theorem abs_colorSign {n : ℕ} {b : Word n} (v : V b) : |colorSign v| = 1 := by
  unfold colorSign
  split <;> norm_num

private theorem edge_colorSign {n : ℕ} {b : Word n} {u v : V b} (h : Edge u v) :
    colorSign v = -colorSign u := by
  have huv := edge_changes_color h
  have hu := color_lt_two u
  have hv := color_lt_two v
  unfold colorSign
  split_ifs <;> first | omega | norm_num

end OMA.S_mo_243065

open OMA.S_mo_243065
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_243065.main := by
  intro n b _ _ P π _ hrow hsupp _ _ hstat a t
  let evolve (μ : V b → ℝ) (v : V b) := ∑ u, μ u * P u v
  let start (v : V b) := if v = a then (1 : ℝ) else 0
  change 1 / 2 ≤ (∑ v, |(evolve^[t]) start v - π v|) / 2
  let signedMass (μ : V b → ℝ) := ∑ v, colorSign v * μ v
  have htransition (u v : V b) : colorSign v * P u v = -colorSign u * P u v := by
    classical
    by_cases h : Edge u v
    · rw [edge_colorSign h]
    · simp [hsupp u v h]
  -- The difference of the two color masses changes sign at every step.
  have hmass (μ : V b → ℝ) : signedMass (evolve μ) = -signedMass μ := by
    calc
      signedMass (evolve μ) = ∑ v, ∑ u, colorSign v * (μ u * P u v) := by
        simp only [signedMass, evolve, Finset.mul_sum]
      _ = ∑ u, ∑ v, -(colorSign u * μ u) * P u v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [show colorSign v * (μ u * P u v) = μ u * (colorSign v * P u v) by ring,
          htransition]
        ring
      _ = -signedMass μ := by
        simp only [← Finset.mul_sum, hrow, mul_one, signedMass, Finset.sum_neg_distrib]
  have hevolve_pi : evolve π = π := funext hstat
  have hpi : signedMass π = 0 := by
    have h := hmass π
    rw [hevolve_pi] at h
    linarith
  have hstart : signedMass start = colorSign a := by
    simp [signedMass, start, mul_ite]
  have habs : ∀ k : ℕ, |signedMass ((evolve^[k]) start)| = 1 := by
    intro k
    induction k with
    | zero => rw [Function.iterate_zero_apply, hstart, abs_colorSign]
    | succ k ih => rw [Function.iterate_succ_apply', hmass, abs_neg, ih]
  have hdiff :
      (∑ v, colorSign v * ((evolve^[t]) start v - π v)) = signedMass ((evolve^[t]) start) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    change signedMass ((evolve^[t]) start) - signedMass π = _
    rw [hpi, sub_zero]
  have hbound : 1 ≤ ∑ v, |(evolve^[t]) start v - π v| := calc
    1 = |∑ v, colorSign v * ((evolve^[t]) start v - π v)| := by
      rw [hdiff, habs t]
    _ ≤ ∑ v, |colorSign v * ((evolve^[t]) start v - π v)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_mul, abs_colorSign, one_mul]
  linarith
