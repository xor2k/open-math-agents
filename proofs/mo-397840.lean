import OMAStatements.S_mo_397840
import Mathlib

open OMA.S_mo_397840

theorem OMA.solution : type_of% @OMA.S_mo_397840.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Group cocycle identities
    intro G X _ _ c hc
    have h1 : ∀ ξ : X, c 1 ξ = 0 := fun ξ => by
      have := hc 1 1 ξ
      rw [one_mul, one_smul] at this
      linarith
    refine ⟨h1, fun g ξ => ?_⟩
    have := hc g⁻¹ g ξ
    rw [inv_mul_cancel, h1 ξ] at this
    linarith
  · -- (2) Busemann-to-cocycle construction
    intro G X Y _ _ _ β x₀ hcoc heq
    dsimp only
    intro g₁ g₂ ξ
    calc β ξ x₀ ((g₁ * g₂)⁻¹ • x₀)
        = β ξ x₀ (g₂⁻¹ • (g₁⁻¹ • x₀)) := by rw [mul_inv_rev, mul_smul]
      _ = β ξ x₀ (g₂⁻¹ • x₀) + β ξ (g₂⁻¹ • x₀) (g₂⁻¹ • (g₁⁻¹ • x₀)) := hcoc ξ x₀ _ _
      _ = β ξ x₀ (g₂⁻¹ • x₀) + β (g₂ • ξ) (g₂ • (g₂⁻¹ • x₀)) (g₂ • (g₂⁻¹ • (g₁⁻¹ • x₀))) := by
            rw [heq g₂ ξ]
      _ = β (g₂ • ξ) x₀ (g₁⁻¹ • x₀) + β ξ x₀ (g₂⁻¹ • x₀) := by
            rw [smul_inv_smul, smul_inv_smul, add_comm]
  · -- (3) Coboundary preserves cocycle law and fixed-point periods
    intro G X _ _ c u hc
    dsimp only
    refine ⟨fun g₁ g₂ ξ => ?_, fun g ξ hfix => ?_⟩
    · rw [hc g₁ g₂ ξ, mul_smul]; ring
    · rw [hfix]; ring
  · -- (4) Poincare upper half-plane Busemann function
    intro x₁ x₂ x₃ y₁ y₂ y₃ a b hy₁ hy₂ hy₃ ha
    dsimp only
    refine ⟨by rw [div_self hy₁.ne', Real.log_one], ?_, ?_⟩
    · rw [← Real.log_mul (div_pos hy₁ hy₂).ne' (div_pos hy₂ hy₃).ne']
      congr 1; field_simp [hy₂.ne', hy₃.ne']
    · congr 1; field_simp [ha.ne', hy₂.ne']
