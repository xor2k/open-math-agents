import OMAStatements.S_mo_323692
import Mathlib

namespace OMA_Helpers

noncomputable def a : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => v 0 * w 1 - v 1 * w 0 + v 2 * w 3 - v 3 * w 2)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem a_apply (v w : Fin 4 → ℝ) :
    a v w = v 0 * w 1 - v 1 * w 0 + v 2 * w 3 - v 3 * w 2 := rfl

theorem a_nondeg (v : Fin 4 → ℝ) (hv : v ≠ 0) : ∃ w, a v w ≠ 0 := by
  by_contra h
  push Not at h
  apply hv
  have h0 := h ![0, 1, 0, 0]
  have h1 := h ![1, 0, 0, 0]
  have h2 := h ![0, 0, 0, 1]
  have h3 := h ![0, 0, 1, 0]
  simp [a_apply] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_323692.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ ω α J hω hα t ht v hv
    refine ⟨J v, ne_of_gt ?_⟩
    have h1 := hω v hv
    have h2 := hα v hv
    obtain ⟨h3, h4⟩ := ht
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le h3 with h | h
    · subst h
      simpa using h1
    · have := mul_pos h h2
      have := mul_nonneg (sub_nonneg.2 h4) h1.le
      linarith
  · simp [OMA.S_mo_323692.ip]
  · intro f g h1 h2
    refine DFunLike.ext f g fun x => ?_
    have hx : x = x.1 • ((1, 0) : ℤ × ℤ) + x.2 • ((0, 1) : ℤ × ℤ) := by
      ext <;> simp
    rw [hx, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h1, h2]
  · intro f lam hl h1 h2
    have h : f (1, -1) = Real.pi * (1 - lam ^ 2) := by
      have : ((1, -1) : ℤ × ℤ) = (1, 0) - (0, 1) := by simp
      rw [this, map_sub, h1, h2]
      ring
    rw [h, mul_pos_iff_of_pos_left Real.pi_pos]
    constructor <;> intro h <;> nlinarith
  · refine ⟨OMA_Helpers.a, -OMA_Helpers.a, ?_, OMA_Helpers.a_nondeg, ?_, ?_⟩
    · intro v
      rw [OMA_Helpers.a_apply]
      ring
    · intro v hv
      obtain ⟨w, hw⟩ := OMA_Helpers.a_nondeg v hv
      exact ⟨w, by simpa using hw⟩
    · refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
      change (1 / 2 : ℝ) * OMA_Helpers.a v w + (1 / 2 : ℝ) * (-OMA_Helpers.a v w) = 0
      ring
