import OMAStatements.S_mo_330294

namespace OMA.S_mo_330294

theorem solution_aux : type_of% @OMA.S_mo_330294.main := by
  refine ⟨?_, ?_⟩
  · intro ε hε
    let c : ℂ := ((ε / 2 : ℝ) : ℂ)
    have hc : c ≠ 0 := by
      simp [c, ne_of_gt hε]
    refine ⟨!![c, 0; 0, 1], ?_, ?_⟩
    · simp [Matrix.det_fin_two, hc]
    · have hinv : (!![c, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![c⁻¹, 0; 0, 1] := by
        apply Matrix.inv_eq_right_inv
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hc]
      rw [hinv]
      intro i j
      fin_cases i <;> fin_cases j
      · simp [B, mul_inv_cancel₀ hc, hε]
      · simp [B, c, abs_of_pos hε, hε]
      · simp [B, hε]
      · simp [B, hε]
  · rintro ⟨A, hA, hAB⟩
    have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
    have hB1 : B = 1 := by
      calc B = (A⁻¹ * A) * B := by rw [hmul, one_mul]
        _ = A⁻¹ * (A * B) := by rw [Matrix.mul_assoc]
        _ = A⁻¹ * (A * B * (A⁻¹ * A)) := by rw [hmul, Matrix.mul_one]
        _ = A⁻¹ * ((A * B * A⁻¹) * A) := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * (1 * A) := by rw [hAB]
        _ = 1 := by rw [one_mul, hmul]
    have h01 : B 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := congrFun (congrFun hB1 0) 1
    simp [B] at h01

end OMA.S_mo_330294

theorem OMA.solution : type_of% @OMA.S_mo_330294.main := OMA.S_mo_330294.solution_aux
