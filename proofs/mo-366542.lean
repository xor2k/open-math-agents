import OMAStatements.S_mo_366542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366542.main := by
  intro 𝕜 _ E _ _ _ x y hy
  intro gap
  have hy2 : 0 < ‖y‖ ^ 2 := by positivity
  have hb : inner 𝕜 y y = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; ring
  set a : 𝕜 := inner 𝕜 y x with ha
  have hn : ‖a • y - ((‖y‖ ^ 2 : ℝ) : 𝕜) • x‖ ^ 2 = ‖y‖ ^ 2 * (‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖a‖ ^ 2) := by
    rw [norm_sub_sq (𝕜 := 𝕜), norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    have h1 : inner 𝕜 y x = a := rfl
    rw [h1]
    have : ‖((‖y‖ ^ 2 : ℝ) : 𝕜)‖ = ‖y‖ ^ 2 := by simp
    rw [this]
    have h3 : (starRingEnd 𝕜) a * (((‖y‖ ^ 2 : ℝ) : 𝕜) * a) = ((‖y‖ ^ 2 * ‖a‖ ^ 2 : ℝ) : 𝕜) := by
      push_cast
      rw [← RCLike.conj_mul]
      ring
    rw [h3, RCLike.ofReal_re]
    ring
  have hgap : gap = ‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖a‖ ^ 2 := by
    show ‖inner 𝕜 y x • y - inner 𝕜 y y • x‖ ^ 2 / ‖y‖ ^ 2 = _
    rw [hb, ← ha, hn]
    field_simp
  have hnn : 0 ≤ gap := by
    show 0 ≤ ‖inner 𝕜 y x • y - inner 𝕜 y y • x‖ ^ 2 / ‖y‖ ^ 2
    positivity
  refine ⟨by rw [hgap]; ring, hnn, ?_⟩
  have hv : (0 < gap) ↔ a • y - ((‖y‖ ^ 2 : ℝ) : 𝕜) • x ≠ 0 := by
    constructor
    · intro h h0
      have : gap = 0 := by
        show ‖inner 𝕜 y x • y - inner 𝕜 y y • x‖ ^ 2 / ‖y‖ ^ 2 = 0
        rw [hb, ← ha, h0]; simp
      linarith
    · intro h
      have : 0 < ‖a • y - ((‖y‖ ^ 2 : ℝ) : 𝕜) • x‖ := norm_pos_iff.mpr h
      show 0 < ‖inner 𝕜 y x • y - inner 𝕜 y y • x‖ ^ 2 / ‖y‖ ^ 2
      rw [hb, ← ha]
      positivity
  rw [hv]
  have hb0 : ((‖y‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast hy2.ne'
  constructor
  · intro h ⟨c, hc⟩
    apply h
    have : a = c * ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
      rw [ha, hc, inner_smul_right, hb]
    rw [this, hc, smul_smul, mul_comm c, sub_self]
  · intro h h'
    apply h
    have h4 : ((‖y‖ ^ 2 : ℝ) : 𝕜) • x = a • y := (sub_eq_zero.mp h').symm
    refine ⟨a / ((‖y‖ ^ 2 : ℝ) : 𝕜), ?_⟩
    rw [div_eq_inv_mul, ← smul_smul, ← h4, smul_smul, inv_mul_cancel₀ hb0, one_smul]
