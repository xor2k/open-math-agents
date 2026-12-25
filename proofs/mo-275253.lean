import OMAStatements.S_mo_275253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275253.main := by
  intro α hα
  dsimp only
  have h1 : ∀ x : ℂ, (1 - α * x) * (1 - x) * (1 - α⁻¹ * x) =
      1 - (α + 1 + α⁻¹) * x + (α + 1 + α⁻¹) * x ^ 2 - x ^ 3 := fun x ↦ by
    field_simp [hα]; ring
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro x hx
    rw [h1 x⁻¹, h1 x]
    field_simp [hx]; ring
  · intro hnorm
    have hinv : α⁻¹ = star α := by
      have hm : α * star α = 1 := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
      exact (eq_inv_of_mul_eq_one_right hm).symm
    have hsum : α + 1 + α⁻¹ = ((2 * α.re + 1 : ℝ) : ℂ) := by
      rw [hinv]
      apply Complex.ext <;> simp [RCLike.star_def] <;> ring
    refine ⟨hsum, ?_⟩
    calc ‖α + 1 + α⁻¹‖ ≤ ‖α + 1‖ + ‖α⁻¹‖ := norm_add_le _ _
      _ ≤ (‖α‖ + ‖(1 : ℂ)‖) + ‖α⁻¹‖ := by linarith [norm_add_le α (1 : ℂ)]
      _ = 3 := by simp [norm_inv, hnorm]; norm_num
  · intro x
    calc (1 - α * x) * (1 - x) * (1 - α⁻¹ * x) * ((1 - α * -x) * (1 - -x) * (1 - α⁻¹ * -x))
        = ((1 - α * x) * (1 + α * x)) * ((1 - x) * (1 + x)) * ((1 - α⁻¹ * x) * (1 + α⁻¹ * x)) := by ring
      _ = (1 - α ^ 2 * x ^ 2) * (1 - x ^ 2) * (1 - (α ^ 2)⁻¹ * x ^ 2) := by
          field_simp [hα]; ring
