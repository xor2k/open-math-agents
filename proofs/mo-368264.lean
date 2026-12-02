import OMAStatements.S_mo_368264
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_368264.main := by
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hr
  have hr2 : r ^ 2 = 2 := by
    rw [hr, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  have hr0 : r ≠ 0 := by
    intro h; rw [h] at hr2; norm_num at hr2
  have hr1 : r ≠ 1 := by
    intro h; rw [h] at hr2; norm_num at hr2
  have hrn1 : -r ≠ 1 := by
    intro h; have : r = -1 := by linear_combination -h
    rw [this] at hr2; norm_num at hr2
  have hrn : r ≠ -r := by
    intro h; apply hr0; linear_combination h / 2
  have hadj : IntermediateField.adjoin ℚ {r} = IntermediateField.adjoin ℚ (Set.range (![r, -r, 1] : Fin 3 → ℂ)) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      apply IntermediateField.subset_adjoin
      rw [Set.mem_singleton_iff] at hz
      exact ⟨0, by simp [hz]⟩
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro z ⟨i, rfl⟩
      fin_cases i
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton r)
      · exact IntermediateField.neg_mem _ (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton r))
      · exact IntermediateField.one_mem _
  refine ⟨3, (Polynomial.X ^ 2 - Polynomial.C 2) * (Polynomial.X - 1), ![r, -r, 1], by norm_num, ?_, ?_, ?_, MvPolynomial.X 0, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    all_goals first | exact hr0 h | exact hr1 h | exact hrn1 h | exact hrn h | exact hrn h.symm | exact hr1 h.symm | exact hrn1 h.symm | skip
  · rw [Fin.prod_univ_three]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    have : (Polynomial.X ^ 2 - Polynomial.C ((algebraMap ℚ ℂ) 2) : Polynomial ℂ) = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (-r)) := by
      rw [Polynomial.C_neg]
      have h2 : (algebraMap ℚ ℂ) 2 = r ^ 2 := by rw [hr2]; simp
      rw [h2, Polynomial.C_pow]; ring
    rw [this]; simp
  · intro h
    apply irrational_sqrt_two
    have : r ∈ IntermediateField.adjoin ℚ (Set.range (![r, -r, 1] : Fin 3 → ℂ)) := by
      rw [← hadj]; exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton r)
    rw [h] at this
    obtain ⟨q, hq⟩ := (IntermediateField.mem_bot).mp this
    exact ⟨q, by
      have : ((q : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by rw [← hr, ← hq]; simp
      exact_mod_cast Complex.ofReal_injective this⟩
  · unfold OMA.S_mo_368264.IsResolvent; rw [MvPolynomial.aeval_X]; exact hadj
  · intro h
    have := @h 1 (Equiv.swap 1 2) (by simp only [OMA.S_mo_368264.conjValue, MvPolynomial.aeval_X, Function.comp]; rfl)
    revert this
    decide
