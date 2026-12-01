import OMAStatements.S_mo_267858

open Matrix OMA.S_mo_267858

theorem OMA.solution : type_of% @OMA.S_mo_267858.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [mass, damping]
  · have h : stiffness = vecMulVec (![1, -1] : Fin 2 → ℝ) (star ![1, -1]) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [stiffness, vecMulVec_apply]
    rw [h]
    exact posSemidef_vecMulVec_self_star _
  · intro i
    fin_cases i <;> norm_num [stiffness, Fin.sum_univ_two]
  · rintro ⟨P, ⟨M, hM, hm⟩, _, ⟨K, hK, hk⟩⟩
    -- The first column of the change of basis is a common eigenvector.
    have hm₀ := congrArg (fun A : ComplexMatrix => A 0 0) hm
    have hm₁ := congrArg (fun A : ComplexMatrix => A 1 0) hm
    have hk₀ := congrArg (fun A : ComplexMatrix => A 0 0) hk
    have hk₁ := congrArg (fun A : ComplexMatrix => A 1 0) hk
    norm_num [mass, mul_apply, Fin.sum_univ_two, hM] at hm₀ hm₁
    norm_num [stiffness, mul_apply, Fin.sum_univ_two, hK] at hk₀ hk₁
    -- The distinct mass entries force one coordinate to vanish.
    have hprod : (P : ComplexMatrix) 0 0 * (P : ComplexMatrix) 1 0 = 0 := by
      linear_combination (P : ComplexMatrix) 0 0 * hm₁ - (P : ComplexMatrix) 1 0 * hm₀
    have hdet := (isUnits_det_units P).ne_zero
    rw [det_fin_two] at hdet
    apply hdet
    -- The nonzero off-diagonal stiffness entries force the other coordinate to vanish.
    rcases mul_eq_zero.mp hprod with h₀ | h₁
    · have h₁ : (P : ComplexMatrix) 1 0 = 0 := by simpa [h₀] using hk₀
      simp [h₀, h₁]
    · have h₀ : (P : ComplexMatrix) 0 0 = 0 := by simpa [h₁] using hk₁
      simp [h₀, h₁]
