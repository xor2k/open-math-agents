import OMAStatements.S_mo_215733

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  classical
  intro n A hA
  dsimp only
  intro x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hxImage, hxBox⟩
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hxImage
    exact ⟨hxBox, k, hk⟩
  · rintro ⟨hxBox, k, hk⟩
    refine ⟨Finset.mem_image.mpr ⟨k, ?_, hk⟩, hxBox⟩
    have hdet : IsUnit A.det := hA ▸ isUnit_one
    have hcoeff : A⁻¹ *ᵥ x = fun i => (k i : ℝ) := by
      rw [← hk, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    apply Int.le_floor.mpr
    have hi : (A⁻¹ *ᵥ x) i = (k i : ℝ) := congrFun hcoeff i
    rw [Int.cast_abs, ← hi, Matrix.mulVec_apply_eq_sum]
    calc
      |∑ j, A⁻¹ i j * x j| ≤ ∑ j, |A⁻¹ i j * x j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |A⁻¹ i j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hxBox j)
