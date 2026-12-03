import OMAStatements.S_mo_310173

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_310173.main := by
  intro n k A B U V hA hM
  apply Matrix.inv_eq_right_inv
  set M : Matrix (Fin k) (Fin k) ℝ := 1 + V * B * A⁻¹ * U
  have hAA : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hMM : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have h0 : (1 : Matrix (Fin k) (Fin k) ℝ) - M⁻¹ - (V * B * A⁻¹ * U) * M⁻¹ = 0 := by
    calc
      (1 : Matrix (Fin k) (Fin k) ℝ) - M⁻¹ - (V * B * A⁻¹ * U) * M⁻¹
        = 1 - (1 + V * B * A⁻¹ * U) * M⁻¹ := by
          rw [Matrix.add_mul, Matrix.one_mul, sub_sub]
      _ = 1 - 1 := by rw [show (1 + V * B * A⁻¹ * U) = M from rfl, hMM]
      _ = 0 := sub_self 1
  have hU0 : U * ((1 : Matrix (Fin k) (Fin k) ℝ) - M⁻¹ - (V * B * A⁻¹ * U) * M⁻¹) * V * B * A⁻¹ = 0 := by
    rw [h0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  calc
    (A + U * V * B) * (A⁻¹ - A⁻¹ * U * M⁻¹ * V * B * A⁻¹)
      = A * (A⁻¹ - A⁻¹ * U * M⁻¹ * V * B * A⁻¹) +
          U * V * B * (A⁻¹ - A⁻¹ * U * M⁻¹ * V * B * A⁻¹) := by
        rw [Matrix.add_mul]
    _ = (A * A⁻¹ - A * (A⁻¹ * U * M⁻¹ * V * B * A⁻¹)) +
          (U * V * B * A⁻¹ - U * V * B * (A⁻¹ * U * M⁻¹ * V * B * A⁻¹)) := by
        rw [Matrix.mul_sub, Matrix.mul_sub]
    _ = (1 - U * M⁻¹ * V * B * A⁻¹) +
          (U * V * B * A⁻¹ - U * ((V * B * A⁻¹ * U) * M⁻¹) * V * B * A⁻¹) := by
        have h1 : A * (A⁻¹ * U * M⁻¹ * V * B * A⁻¹) = U * M⁻¹ * V * B * A⁻¹ := by
          simp only [← Matrix.mul_assoc, hAA, Matrix.one_mul]
        have h2 : U * V * B * (A⁻¹ * U * M⁻¹ * V * B * A⁻¹) =
            U * ((V * B * A⁻¹ * U) * M⁻¹) * V * B * A⁻¹ := by
          simp only [Matrix.mul_assoc]
        rw [hAA, h1, h2]
    _ = 1 + U * ((1 : Matrix (Fin k) (Fin k) ℝ) - M⁻¹ - (V * B * A⁻¹ * U) * M⁻¹) * V * B * A⁻¹ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        abel
    _ = 1 := by rw [hU0, add_zero]
