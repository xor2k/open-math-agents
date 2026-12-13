import OMAStatements.S_mo_172502

open MvPolynomial OMA.S_mo_172502

theorem OMA.solution : type_of% @OMA.S_mo_172502.main := by
  intro p hp h k _ _ a ha
  have hp0 : p ≠ 0 := by omega
  have hp1 : p - 1 ≠ 0 := by omega
  have hp2 : p - 1 - 1 ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rosenlichtProj
    apply IsHomogeneous.add
    · apply IsHomogeneous.sub
      · simpa using (isHomogeneous_X (R := k) (1 : Fin 3)).pow p
      · simpa [show 1 + (p - 1) = p by omega] using
          (isHomogeneous_X (R := k) (0 : Fin 3)).mul ((isHomogeneous_X (R := k) (2 : Fin 3)).pow (p - 1))
    · simpa using (isHomogeneous_C (σ := Fin 3) a).mul ((isHomogeneous_X (R := k) (0 : Fin 3)).pow p)
  · intro K _ _
    haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    refine ⟨?_, ?_, ?_⟩
    · simp [rosenlichtAffine, zero_pow hp0]
    · intro u v hu hv
      simp only [rosenlichtAffine, map_add, map_sub, map_pow, map_mul, eval_X, eval_C,
        Pi.add_apply] at hu hv ⊢
      rw [add_pow_char, add_pow_char]
      linear_combination hu + hv
    · intro u
      simp [rosenlichtAffine, pderiv_C_mul, pderiv_pow, CharP.cast_eq_zero K p]
  · intro y hy
    simp [rosenlichtInfChart, zero_pow hp1] at hy
    apply ha (-y)
    rw [(hp.out.odd_of_ne_two (by omega)).neg_pow]
    exact (neg_eq_of_add_eq_zero_right hy)
  · intro K _ _ α hα
    haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    refine ⟨?_, ?_, ?_⟩
    · simpa [rosenlichtInfChart, zero_pow hp1] using hα
    · simp [rosenlichtInfChart, pderiv_pow, CharP.cast_eq_zero K p, zero_pow hp2]
    · simp [rosenlichtInfChart, pderiv_pow, CharP.cast_eq_zero K p, zero_pow hp2]
