import OMAStatements.S_mo_140820

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_140820.main := by
  intro n A U hA hS
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hSS : (1 + U.transpose * A⁻¹ * U) * (1 + U.transpose * A⁻¹ * U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)
  apply Matrix.inv_eq_right_inv
  calc
    (A + U * U.transpose) *
        (A⁻¹ - A⁻¹ * U * (1 + U.transpose * A⁻¹ * U)⁻¹ * U.transpose * A⁻¹)
      = (A * A⁻¹ + U * U.transpose * A⁻¹) -
          (A * A⁻¹ * U + U * (U.transpose * A⁻¹ * U)) *
            (1 + U.transpose * A⁻¹ * U)⁻¹ * U.transpose * A⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
    _ = (1 + U * U.transpose * A⁻¹) -
          (U * (1 + U.transpose * A⁻¹ * U)) *
            (1 + U.transpose * A⁻¹ * U)⁻¹ * U.transpose * A⁻¹ := by
          rw [hAA, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
    _ = (1 + U * U.transpose * A⁻¹) -
          U * ((1 + U.transpose * A⁻¹ * U) * (1 + U.transpose * A⁻¹ * U)⁻¹) *
            U.transpose * A⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [hSS, Matrix.mul_one]
          abel
