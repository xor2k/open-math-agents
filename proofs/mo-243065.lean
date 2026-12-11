import OMAStatements.S_mo_243065

open scoped BigOperators

namespace OMA.S_mo_243065

private def weight {n : ℕ} (w : Word n) : ℕ :=
  (w.map Fin.val).sum

private theorem comm_weight {n : ℕ} {x y : Word n} (h : Relation.EqvGen Comm x y) :
    weight x = weight y := by
  induction h with
  | rel x y h =>
    obtain ⟨l, r, i, j, _, rfl, rfl⟩ := h
    simp only [weight, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z h k ih₁ ih₂ => exact ih₁.trans ih₂

private theorem triple_parity {n : ℕ} {x y : Word n} (h : Triple x y) :
    weight x % 2 ≠ weight y % 2 := by
  obtain ⟨l, r, i, j, hij, rfl, rfl⟩ := h
  simp only [weight, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

private def color {n : ℕ} {b : Word n} : V b → ℕ :=
  Quotient.lift (fun x : H b => weight x.val % 2)
    (fun _ _ h => congrArg (fun k : ℕ => k % 2) (comm_weight h))

private theorem color_lt {n : ℕ} {b : Word n} (v : V b) : color v < 2 := by
  refine Quotient.inductionOn v ?_
  intro x
  exact Nat.mod_lt _ (by decide)

private theorem edge_color {n : ℕ} {b : Word n} {u v : V b} (h : Edge u v) :
    color u ≠ color v := by
  obtain ⟨x, y, rfl, rfl, h | h⟩ := h
  · exact triple_parity h
  · exact (triple_parity h).symm

end OMA.S_mo_243065

open OMA.S_mo_243065

theorem OMA.solution : type_of% @OMA.S_mo_243065.main := by
  classical
  intro n b instF instD P π _hP hrow hzero _hπ_nonneg _hπ_sum hstat a t
  let evolve (μ : V b → ℝ) (v : V b) := ∑ u, μ u * P u v
  let start (v : V b) : ℝ := if v = a then 1 else 0
  let sign (v : V b) : ℝ := if color v = 0 then 1 else -1
  let moment (μ : V b → ℝ) := ∑ v, μ v * sign v
  have hsign (u v : V b) (h : Edge u v) : sign v = -sign u := by
    have hu := color_lt u
    have hv := color_lt v
    have huv := edge_color h
    by_cases h₁ : color u = 0
    · have h₂ : color v ≠ 0 := by omega
      simp [sign, h₁, h₂]
    · have h₂ : color v = 0 := by omega
      simp [sign, h₁, h₂]
  have hsabs (v : V b) : |sign v| = 1 := by
    by_cases h : color v = 0 <;> simp [sign, h]
  have hrowSign (u : V b) : (∑ v, P u v * sign v) = -sign u := by
    calc
      _ = ∑ v, P u v * (-sign u) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases he : Edge u v
        · rw [hsign u v he]
        · rw [hzero u v he, zero_mul, zero_mul]
      _ = _ := by rw [← Finset.sum_mul, hrow u, one_mul]
  have hmoment (μ : V b → ℝ) : moment (evolve μ) = -moment μ := by
    calc
      moment (evolve μ) = ∑ v, ∑ u, μ u * (P u v * sign v) := by
        simp only [moment, evolve, Finset.sum_mul, mul_assoc]
      _ = ∑ u, ∑ v, μ u * (P u v * sign v) := Finset.sum_comm
      _ = -moment μ := by
        simp only [← Finset.mul_sum, hrowSign, mul_neg, Finset.sum_neg_distrib, moment]
  have hfixed : evolve π = π := funext hstat
  have hπ : moment π = 0 := by
    have h := hmoment π
    rw [hfixed] at h
    linarith
  have hstart : moment start = sign a := by
    simp [moment, start, ite_mul]
  have hmiter (k : ℕ) : |moment ((evolve^[k]) start)| = 1 := by
    induction k with
    | zero => rw [Function.iterate_zero_apply, hstart, hsabs]
    | succ k ih => rw [Function.iterate_succ_apply', hmoment, abs_neg, ih]
  let μ := (evolve^[t]) start
  have hμ : |moment μ| = 1 := hmiter t
  have hd : (∑ v, (μ v - π v) * sign v) = moment μ := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    change moment μ - moment π = moment μ
    rw [hπ, sub_zero]
  have hbound :=
    Finset.abs_sum_le_sum_abs (fun v => (μ v - π v) * sign v) (Finset.univ : Finset (V b))
  simp only [hd, hμ, abs_mul, hsabs, mul_one] at hbound
  change 1 / 2 ≤ (∑ v, |μ v - π v|) / 2
  linarith
