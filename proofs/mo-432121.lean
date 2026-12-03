import OMAStatements.S_mo_432121

open OMA.S_mo_432121

theorem OMA.solution : type_of% @OMA.S_mo_432121.main := by
  intro M hM hpos
  rcases hM with ⟨u, rfl⟩
  have hprod :
      (↑u : Matrix (Fin 2) (Fin 2) ℤ).det *
        (↑(u⁻¹) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [← Matrix.det_mul]
    change (↑(u * u⁻¹) : Matrix (Fin 2) (Fin 2) ℤ).det = 1
    simp
  have hinv_pos : 0 < (↑(u⁻¹) : Matrix (Fin 2) (Fin 2) ℤ).det := by
    by_contra! h
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hpos.le h
    rw [hprod] at hnonpos
    omega
  have hinv_ge_one : 1 ≤ (↑(u⁻¹) : Matrix (Fin 2) (Fin 2) ℤ).det := by
    omega
  have hle : (↑u : Matrix (Fin 2) (Fin 2) ℤ).det ≤ 1 := by
    simpa only [mul_one, hprod] using
      (mul_le_mul_of_nonneg_left hinv_ge_one hpos.le)
  omega
