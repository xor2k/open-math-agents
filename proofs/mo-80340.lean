import OMAStatements.S_mo_80340

theorem OMA.solution : type_of% @OMA.S_mo_80340.main := by
  intro k m A U B hA hB hC
  let C := B⁻¹ + U.transpose * A⁻¹ * U
  let M := A + U * B * U.transpose
  change M⁻¹ = A⁻¹ - A⁻¹ * U * C⁻¹ * U.transpose * A⁻¹
  have hAA : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hBB : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hCC : C * C⁻¹ = 1 :=
    Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC)
  have hUB : U * B * B⁻¹ = U := by
    rw [Matrix.mul_assoc, hBB, Matrix.mul_one]
  have hMU : M * (A⁻¹ * U) = U * B * C := by
    dsimp [M, C]
    rw [Matrix.add_mul, ← Matrix.mul_assoc A, hAA, Matrix.one_mul, Matrix.mul_add, hUB]
    simp only [Matrix.mul_assoc]
  have hMA : M * A⁻¹ = 1 + U * B * U.transpose * A⁻¹ := by
    dsimp [M]
    rw [Matrix.add_mul, hAA]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_sub, ← Matrix.mul_assoc M, ← Matrix.mul_assoc M, ← Matrix.mul_assoc M,
    hMU, Matrix.mul_assoc (U * B), hCC, Matrix.mul_one, hMA, add_sub_cancel_right]
