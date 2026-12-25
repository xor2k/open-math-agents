import OMAStatements.S_mo_402533
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402533.main := by
  intro E _ _ u x₀ r α C hr
  have hp : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have key : ∀ x y : E, |OMA.S_mo_402533.blowup E u x₀ r α x
      - OMA.S_mo_402533.blowup E u x₀ r α y| = |u (x₀ + r • x) - u (x₀ + r • y)| / r ^ α := by
    intro x y
    unfold OMA.S_mo_402533.blowup
    rw [← sub_div, abs_div, abs_of_pos hp, sub_sub_sub_cancel_right]
  have hn : ∀ x y : E, ‖(x₀ + r • x) - (x₀ + r • y)‖ ^ α = r ^ α * ‖x - y‖ ^ α := by
    intro x y
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
      Real.mul_rpow hr.le (norm_nonneg _)]
  constructor
  · intro h x y
    rw [key, div_le_iff₀ hp]
    have := h (x₀ + r • x) (x₀ + r • y)
    rw [hn] at this
    linarith
  · intro h x y
    have hs : ∀ z : E, x₀ + r • (r⁻¹ • (z - x₀)) = z := by
      intro z
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    have h1 := h (r⁻¹ • (x - x₀)) (r⁻¹ • (y - x₀))
    have h2 := hn (r⁻¹ • (x - x₀)) (r⁻¹ • (y - x₀))
    rw [key, div_le_iff₀ hp, hs, hs] at h1
    rw [hs, hs] at h2
    rw [h2]
    linarith
