import OMAStatements.S_mo_382398
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_382398.main := by
  intro K F x x₀ t ht hK hF hx
  rw [hx]
  have hint : 0 ≤ ∫ s in (0:ℝ)..t, K t s * F (x s) := by
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact mul_nonneg (hK s hs) (hF s hs)
  linarith
