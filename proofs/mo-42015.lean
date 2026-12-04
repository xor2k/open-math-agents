import OMAStatements.S_mo_42015
open OMA.S_mo_42015

theorem OMA.solution : type_of% @OMA.S_mo_42015.main := by
  intro q hq h
  obtain ⟨I, h₁, h₂⟩ := h
  have heq : (fun u : U => u.val.det * (u⁻¹ * (1 : U)).val.det) =
      (fun _ : U => (1 : ℂ) * 1) := by
    funext u
    rw [← Matrix.det_mul]
    change (↑(u * (u⁻¹ * (1 : U))) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 * 1
    rw [mul_one, mul_inv_cancel, one_mul]
    exact Matrix.det_one
  have hρ : (rho q).det = q := by
    simp [rho, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [heq, h₁, hρ] at h₂
  have hinv : q⁻¹ = 1 := by
    simpa using h₂.symm
  apply hq
  simpa using congrArg (fun z : ℂ => z⁻¹) hinv
