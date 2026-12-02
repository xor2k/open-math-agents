import OMAStatements.S_mo_482125
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro h
  refine h 1 one_pos ⟨fun θ => (1 + θ)⁻¹, ?_, by simp, ?_⟩
  · intro θ hθ
    have hne : (1 + θ) ≠ 0 := by positivity
    have hd : HasDerivAt (fun θ : ℝ => (1 + θ)⁻¹) (-1 / (1 + θ) ^ 2) θ := by
      have := ((hasDerivAt_id θ).const_add 1).fun_inv hne
      simpa using this
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    field_simp
    ring
  · have hd : HasDerivAt (fun θ : ℝ => (1 + θ)⁻¹) (-1 / (1 + (0:ℝ)) ^ 2) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_add 1).fun_inv (by norm_num)
      simpa using this
    rw [hd.deriv]; norm_num
