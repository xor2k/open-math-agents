import OMAStatements.S_mo_245331

open Matrix

/-- Disproof of the idempotency claim for `β(a)` in `M₂(ℂ)` using `a = !![0, 1; 0, 0]`. -/
theorem OMA.solution : type_of% @OMA.S_mo_245331.main := by
  intro h
  let a : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  have ha_star : star a = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a]
  have hmul : a * star a + 1 = !![(2 : ℂ), 0; 0, 1] := by
    rw [ha_star]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [a]; try norm_num)
  have hunit : IsUnit (a * star a + 1) := by
    rw [hmul, Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two]
  have heq := h a hunit
  have hinv : (a * star a + 1)⁻¹ = !![(2 : ℂ)⁻¹, 0; 0, 1] := by
    rw [hmul]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h00 := congr_fun (congr_fun heq (Sum.inl 0)) (Sum.inl 0)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁] at h00
  rw [hinv, ha_star] at h00
  simp [a] at h00
