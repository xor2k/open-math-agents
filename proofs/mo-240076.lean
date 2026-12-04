import OMAStatements.S_mo_240076

open OMA.S_mo_240076
open Polynomial

lemma mo240076_quartic_irreducible (n : ℤ) :
    Irreducible (X ^ 4 + C (4 * n + 2) : Polynomial ℤ) := by
  have hm : (X ^ 4 + C (4 * n + 2) : Polynomial ℤ).Monic := by
    exact monic_X_pow_add_C _ (by decide)
  have hd : (X ^ 4 + C (4 * n + 2) : Polynomial ℤ).degree = 4 := by
    rw [degree_X_pow_add_C] <;> decide
  have hp : (Ideal.span ({2} : Set ℤ)).IsPrime := by
    exact (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  apply irreducible_of_eisenstein_criterion hp
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro k hk
    rw [hd] at hk
    have hk4 : k < 4 := by exact_mod_cast hk
    rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, coeff_C]
    split_ifs
    · rw [Ideal.mem_span_singleton]
      exact ⟨2 * n + 1, by ring⟩
    · exact Ideal.zero_mem _
  · rw [hd]
    decide
  · rw [coeff_add, coeff_X_pow, if_neg (by decide), zero_add, coeff_C_zero,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num
  · exact hm.isPrimitive

theorem OMA.solution : type_of% @OMA.S_mo_240076.main := by
  let f : ℤ → ℤ × ℤ := fun n => (12 * (4 * n + 2), 0)
  have hf : Function.Injective f := by
    intro m n h
    have hh := congrArg Prod.fst h
    change 12 * (4 * m + 2) = 12 * (4 * n + 2) at hh
    linarith
  refine (Set.infinite_range_of_injective hf).mono ?_
  rintro AB ⟨n, rfl⟩
  refine ⟨1, 0, 0, 0, 4 * n + 2, by norm_num, ?_, ?_, ?_⟩
  · simpa using mo240076_quartic_irreducible n
  · simp [f]
  · simp [f]
