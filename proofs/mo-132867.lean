import OMAStatements.S_mo_132867

open MvPolynomial OMA.S_mo_132867

private theorem mem_zeroLocus_span_eval {K ι : Type*} [Field K]
    (S : Set (MvPolynomial ι K)) (x : ι → K) :
    x ∈ zeroLocus K (Ideal.span S) ↔ ∀ f ∈ S, eval x f = 0 := by
  simp only [zeroLocus_span, Set.mem_ofPred_eq, aeval_eq_eval]

-- adapted from `OMA.solution` in proofs/mo-123595.lean
private theorem span_eq_top_iff_no_common_zero {K ι : Type*} [Field K] [IsAlgClosed K]
    [Finite ι] (S : Set (MvPolynomial ι K)) :
    Ideal.span S = ⊤ ↔ ¬ ∃ x : ι → K, ∀ f ∈ S, eval x f = 0 := by
  constructor
  · rintro h ⟨x, hx⟩
    have hx' := (mem_zeroLocus_span_eval S x).2 hx
    simp [h] at hx'
  · intro h
    have hr : (1 : MvPolynomial ι K) ∈ (Ideal.span S).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
      intro x hx
      exact (h ⟨x, (mem_zeroLocus_span_eval S x).1 hx⟩).elim
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hr
    exact (Ideal.eq_top_iff_one _).2 (by simpa using hm)

private theorem redundancy_iff {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔
      redundancyIdeal S p = ⊤ := by
  rw [redundancyIdeal, span_eq_top_iff_no_common_zero]
  constructor
  · rintro h ⟨y, hy⟩
    have hp : eval (y ∘ some) p = 0 := h _ fun f hf => by
      rw [← eval_rename]
      exact hy _ (Set.mem_union_left _ ⟨f, hf, rfl⟩)
    have hw := hy _ (Set.mem_union_right _ (Set.mem_singleton _))
    exact one_ne_zero (by simpa only [map_sub, map_one, map_mul, eval_X, eval_rename,
      hp, mul_zero, sub_zero] using hw)
  · intro h x hx
    by_contra hp
    let y : Option (Fin n) → K := fun i => i.elim (eval x p)⁻¹ x
    have hy : y ∘ some = x := rfl
    apply h
    refine ⟨y, ?_⟩
    intro f hf
    rcases hf with ⟨q, hq, rfl⟩ | hf
    · rw [eval_rename, hy]
      exact hx q hq
    · rw [Set.mem_singleton_iff] at hf
      subst f
      simp only [map_sub, map_one, map_mul, eval_X, eval_rename, hy]
      change 1 - (eval x p)⁻¹ * eval x p = 0
      rw [inv_mul_cancel₀ hp, sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_132867.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact redundancy_iff
  · intro K _ _ n S T
    simp_rw [← redundancy_iff, zeroLocus_span, Set.ext_iff, Set.mem_ofPred_eq,
      aeval_eq_eval, Finset.mem_coe]
    constructor
    · intro h
      exact ⟨fun p hp x hx => (h x).1 hx p hp, fun p hp x hx => (h x).2 hx p hp⟩
    · rintro ⟨hS, hT⟩ x
      exact ⟨fun hx p hp => hS p hp x hx, fun hx p hp => hT p hp x hx⟩
  · intro h
    simpa using h 1 0 0 (by simp)
