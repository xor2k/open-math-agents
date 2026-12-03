import OMAStatements.S_mo_158437

open OMA.S_mo_158437
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_158437.main := by
  intro K U V W _ _ _ _ _ _ A B C D E F G H I hA hS
  have hM : IsUnit (fromBlocks A C G I).det := by
    letI : Invertible A := ((Matrix.isUnit_iff_isUnit_det A).mpr hA).invertible
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    exact hA.mul hS
  refine ⟨hM, ?_⟩
  let Y : Matrix W V K := (I - G * A⁻¹ * C)⁻¹ * (H - G * A⁻¹ * B)
  let X : Matrix U V K := A⁻¹ * (B - C * Y)
  have hAX : A * X = B - C * Y :=
    Matrix.mul_nonsing_inv_cancel_left A (B - C * Y) hA
  have hSY : (I - G * A⁻¹ * C) * Y = H - G * A⁻¹ * B :=
    Matrix.mul_nonsing_inv_cancel_left (I - G * A⁻¹ * C) (H - G * A⁻¹ * B) hS
  have hTop : A * X + C * Y = B := by
    rw [hAX, sub_add_cancel]
  have hBottom : G * X + I * Y = H := by
    calc
      G * X + I * Y = G * A⁻¹ * B + (I - G * A⁻¹ * C) * Y := by
        dsimp only [X]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
      _ = H := by
        rw [hSY]
        abel
  have hSystem : fromBlocks A C G I * fromRows X Y = fromRows B H := by
    rw [Matrix.fromBlocks_mul_fromRows, hTop, hBottom]
  have hSolve : (fromBlocks A C G I)⁻¹ * fromRows B H = fromRows X Y := by
    rw [← hSystem]
    exact Matrix.nonsing_inv_mul_cancel_left (fromBlocks A C G I) (fromRows X Y) hM
  have hProduct : D * X + F * Y = D * A⁻¹ * B + (F - D * A⁻¹ * C) * Y := by
    dsimp only [X]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hRight :
      fromCols D F * (fromBlocks A C G I)⁻¹ * fromRows B H =
        D * A⁻¹ * B + (F - D * A⁻¹ * C) * Y := by
    rw [Matrix.mul_assoc, hSolve, Matrix.fromCols_mul_fromRows, hProduct]
  rw [hRight, Matrix.mul_assoc (F - D * A⁻¹ * C)]
  change (E - D * A⁻¹ * B) - (F - D * A⁻¹ * C) * Y =
    E - (D * A⁻¹ * B + (F - D * A⁻¹ * C) * Y)
  abel
