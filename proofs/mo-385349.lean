import OMAStatements.S_mo_385349
import Mathlib.Logic.Equiv.Fintype

namespace OMA.Mo385349

open OMA.S_mo_385349
open scoped BigOperators Classical

private theorem complete {ι : Type*} [Fintype ι] (p q : ι → Prop)
    [DecidablePred p] [DecidablePred q] (e : Subtype p ≃ Subtype q)
    (color : Subtype p → Bool) :
    ∃ m : Plan ι,
      (∀ i : Subtype p, m.1 i = (e i : ι) ∧ m.2 i = some (color i)) ∧
      (∀ i, ¬p i → m.2 i = none) := by
  refine ⟨(e.extendSubtype, fun i => if hi : p i then some (color ⟨i, hi⟩) else none), ?_, ?_⟩
  · intro i
    exact ⟨e.extendSubtype_apply_of_mem i i.property, dif_pos i.property⟩
  · intro i hi
    exact dif_neg hi

private theorem exponent_tag {ι : Type*} [Fintype ι]
    (w : ι → ι → Bool → ℕ) (m : Plan ι) (i j : ι) (c : Option Bool) :
    exponent w m (Sum.inl (i, j, c)) = if m.1 i = j ∧ m.2 i = c then 1 else 0 := by
  classical
  rw [exponent, Finset.sum_apply', Finset.sum_eq_single i]
  · simp [edgeExp, Finsupp.single_apply]
  · intro k _ hki
    simp [edgeExp, hki]
  · simp

private theorem exponent_injective {ι : Type*} [Fintype ι]
    (w : ι → ι → Bool → ℕ) : Function.Injective (exponent w : Plan ι → _) := by
  classical
  intro m n h
  have tags (i : ι) : n.1 i = m.1 i ∧ n.2 i = m.2 i := by
    have hi := congrArg (fun e : Var ι →₀ ℕ => e (Sum.inl (i, m.1 i, m.2 i))) h
    simpa [exponent_tag, eq_comm (a := (1 : ℕ))] using hi
  exact (Prod.ext (Equiv.ext fun i => (tags i).1) (funext fun i => (tags i).2)).symm

private theorem exponent_count {ι : Type*} [Fintype ι]
    (w : ι → ι → Bool → ℕ) (m : Plan ι) (c : Bool) :
    exponent w m (Sum.inr (some c)) = count m c := by
  cases c <;> simp [exponent, Finset.sum_apply', edgeExp, count]

private theorem exponent_weight {ι : Type*} [Fintype ι]
    (w : ι → ι → Bool → ℕ) (m : Plan ι) :
    exponent w m (Sum.inr none) = weight w m := by
  simp [exponent, Finset.sum_apply', edgeExp, weight]

private theorem tagged_det {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (allowed : ι → ι → Option Bool → Bool) (w : ι → ι → Bool → ℕ) :
    (taggedMatrix (R := R) allowed w).det =
      ∑ m : Plan ι, if permitted allowed m then
        MvPolynomial.monomial (exponent w m) ((Equiv.Perm.sign m.1 : ℤ) : R)
      else 0 := by
  classical
  rw [Matrix.det_apply', Fintype.sum_prod_type]
  simp only [taggedMatrix, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← MvPolynomial.monomial_sum_prod]
  by_cases h : permitted allowed (σ, c)
  · rw [if_pos h]
    have hp : (∏ i : ι, (if allowed i (σ i) (c i) then (1 : R) else 0)) = 1 :=
      Finset.prod_eq_one fun i _ => if_pos (h i)
    rw [hp, ← map_intCast (MvPolynomial.C : R →+* MvPolynomial (Var ι) R),
      MvPolynomial.C_mul_monomial, mul_one]
    rfl
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : (∏ k : ι, (if allowed k (σ k) (c k) then (1 : R) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hz, map_zero, mul_zero]

private theorem tagged_coeff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (allowed : ι → ι → Option Bool → Bool) (w : ι → ι → Bool → ℕ) (d : Var ι →₀ ℕ) :
    MvPolynomial.coeff d (taggedMatrix (R := R) allowed w).det =
      ∑ m : Plan ι, if exponent w m = d ∧ permitted allowed m then
        ((Equiv.Perm.sign m.1 : ℤ) : R) else 0 := by
  classical
  rw [tagged_det, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : permitted allowed m <;> simp [h]

private theorem realization {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Nontrivial R]
    (allowed : ι → ι → Option Bool → Bool) (w : ι → ι → Bool → ℕ) :
    (∀ m : Plan ι, permitted allowed m →
      MvPolynomial.coeff (exponent w m) (taggedMatrix (R := R) allowed w).det =
        ((Equiv.Perm.sign m.1 : ℤ) : R)) ∧
    ∀ r b s : ℕ,
      (∃ m : Plan ι, permitted allowed m ∧
        count m true = r ∧ count m false = b ∧ weight w m = s) ↔
      (∃ d ∈ (taggedMatrix (R := R) allowed w).det.support,
        d (Sum.inr (some true)) = r ∧ d (Sum.inr (some false)) = b ∧ d (Sum.inr none) = s) := by
  classical
  have coefficient (m : Plan ι) (hm : permitted allowed m) :
      MvPolynomial.coeff (exponent w m) (taggedMatrix (R := R) allowed w).det =
        ((Equiv.Perm.sign m.1 : ℤ) : R) := by
    rw [tagged_coeff, Finset.sum_eq_single m]
    · simp [hm]
    · intro n _ hnm
      simp [show exponent w n ≠ exponent w m from fun heq => hnm (exponent_injective w heq)]
    · simp
  refine ⟨coefficient, fun r b s => ?_⟩
  constructor
  · rintro ⟨m, hm, hr, hb, hs⟩
    refine ⟨exponent w m, ?_, by simpa [exponent_count] using hr,
      by simpa [exponent_count] using hb, by simpa [exponent_weight] using hs⟩
    rw [MvPolynomial.mem_support_iff, coefficient m hm]
    exact Units.ne_zero ((Equiv.Perm.sign m.1).map (Int.castRingHom R).toMonoidHom)
  · rintro ⟨d, hd, hr, hb, hs⟩
    rw [MvPolynomial.mem_support_iff, tagged_coeff] at hd
    have hex : ∃ m : Plan ι, exponent w m = d ∧ permitted allowed m := by
      by_contra h
      exact hd (Finset.sum_eq_zero fun m _ => if_neg fun hm => h ⟨m, hm⟩)
    obtain ⟨m, rfl, hm⟩ := hex
    exact ⟨m, hm, exponent_count w m true ▸ hr, exponent_count w m false ▸ hb,
      exponent_weight w m ▸ hs⟩

private theorem rounding {ι : Type*} [Fintype ι] (w : ι → ι → Bool → ℕ)
    (factor unit : ℕ) (hu : 0 < unit) (m n : Plan ι)
    (h : weight (fun i j c => factor * w i j c / unit) m ≤
      weight (fun i j c => factor * w i j c / unit) n) :
    factor * weight w m ≤ factor * weight w n + Fintype.card ι * (unit - 1) := by
  let rounded (i j : ι) (c : Bool) := factor * w i j c / unit
  let scaledEdge (p : Plan ι) (i : ι) := factor * edgeWeight w i (p.1 i) (p.2 i)
  have roundEdge (p : Plan ι) (i : ι) :
      edgeWeight rounded i (p.1 i) (p.2 i) = scaledEdge p i / unit := by
    cases hc : p.2 i <;> simp [hc, rounded, scaledEdge, edgeWeight]
  have decompose (p : Plan ι) :
      factor * weight w p = unit * weight rounded p + ∑ i, scaledEdge p i % unit := by
    simp only [weight, Finset.mul_sum, roundEdge, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Nat.div_add_mod (scaledEdge p i) unit).symm
  calc
    factor * weight w m = unit * weight rounded m + ∑ i, scaledEdge m i % unit :=
      decompose m
    _ ≤ unit * weight rounded n + ∑ _ : ι, (unit - 1) := by
      refine Nat.add_le_add (Nat.mul_le_mul_left unit h) (Finset.sum_le_sum fun i _ => ?_)
      exact Nat.le_sub_one_of_lt (Nat.mod_lt (scaledEdge m i) hu)
    _ ≤ factor * weight w n + Fintype.card ι * (unit - 1) := by
      rw [decompose n, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact Nat.add_le_add_right (Nat.le_add_right _ _) _

private theorem two_row_weights (j k : Fin 2) (c d : Option Bool) :
    j ≠ k →
    uses c true + uses d true = 1 →
    uses c false + uses d false = 1 →
    edgeWeight gapWeight 0 j c + edgeWeight gapWeight 1 k d = 1 := by
  revert j k c d
  decide

private theorem sum_bool {R : Type*} [AddCommMonoid R] (f : Bool → R) :
    ∑ c, f c = f true + f false := by
  simp

private theorem gap :
    (∃ m : Plan (Fin 2), count m true = 1 ∧ count m false = 1 ∧ weight gapWeight m = 1) ∧
    (∀ m : Plan (Fin 2), count m true = 1 → count m false = 1 → weight gapWeight m = 1) ∧
    (∃ f, quotaRelaxation f ∧ relaxationValue f = 2) ∧
    (∀ f, quotaRelaxation f → relaxationValue f ≤ 2) ∧
    ∀ penalty : ℚ, ∃ m : Plan (Fin 2),
      (weight gapWeight m : ℚ) - penalty * ((count m true : ℚ) - 1) ≥ 2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := Ne.symm h01
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let mixed : Plan (Fin 2) := (Equiv.refl _, fun i => some (if i = 0 then true else false))
    exact ⟨mixed, by
      norm_num [mixed, count, uses, weight, edgeWeight, gapWeight, Fin.sum_univ_two, h10]⟩
  · intro m
    simpa only [count, weight, Fin.sum_univ_two] using
      two_row_weights (m.1 0) (m.1 1) (m.2 0) (m.2 1) (m.1.injective.ne h01)
  · let f (i j : Fin 2) (c : Bool) : ℚ := (gapWeight i j c : ℚ) / 2
    refine ⟨f, ⟨fun i j c => div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [f, Fin.sum_univ_two, sum_bool, gapWeight, h01, h10]
    · intro j
      fin_cases j <;> norm_num [f, Fin.sum_univ_two, sum_bool, gapWeight, h01, h10]
    · intro c
      cases c <;> norm_num [f, Fin.sum_univ_two, gapWeight, h01, h10]
    · norm_num [f, relaxationValue, Fin.sum_univ_two, sum_bool, gapWeight, h01, h10]
  · intro f hf
    calc
      relaxationValue f ≤ ∑ i, ∑ j, ∑ c, f i j c := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun c _ => ?_
        unfold gapWeight
        split <;> simp [hf.1]
      _ = 2 := by
        simp only [hf.2.1]
        norm_num [Fin.sum_univ_two]
  · intro penalty
    rcases le_total penalty 0 with hp | hp
    · refine ⟨(Equiv.refl _, fun _ => some true), ?_⟩
      norm_num [weight, edgeWeight, gapWeight, count, uses, Fin.sum_univ_two]
      linarith
    · refine ⟨(Equiv.swap 0 1, fun _ => some false), ?_⟩
      norm_num [weight, edgeWeight, gapWeight, count, uses, Fin.sum_univ_two, h01, h10]
      linarith

end OMA.Mo385349

open OMA.Mo385349 in
theorem OMA.solution : type_of% @OMA.S_mo_385349.main := by
  exact ⟨@complete, @realization, @rounding, gap⟩
