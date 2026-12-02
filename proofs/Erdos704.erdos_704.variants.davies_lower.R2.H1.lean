import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R2
import Mathlib

/-! For `c < 2`, choose `m` with `c (m+1) ≤ 2m+1`; then `cⁿ (m+1)ⁿ ≤ (2m+1)ⁿ ≤ k (m+1)ⁿ`. -/

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R2.H1 := by
  intro h c hc
  obtain ⟨hc0, hc2⟩ := hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 - c))
  have hpos : (0 : ℝ) < 2 - c := by linarith
  have hm1 : (1 : ℝ) < (m + 1) * (2 - c) := by
    have := (div_lt_iff₀ hpos).1 hm
    nlinarith
  have hcm : c * (m + 1) ≤ 2 * m + 1 := by nlinarith
  filter_upwards [h m] with n hn k hk
  have h1 := hn k hk
  have h2 : (c * (m + 1)) ^ n ≤ ((2 * m + 1 : ℕ) : ℝ) ^ n := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast; exact hcm
  have h3 : (((2 * m + 1) ^ n : ℕ) : ℝ) ≤ ((k * (m + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2 h3
  rw [mul_pow] at h2
  have hp : (0 : ℝ) < ((m : ℝ) + 1) ^ n := by positivity
  have : c ^ n * ((m : ℝ) + 1) ^ n ≤ k * ((m : ℝ) + 1) ^ n := h2.trans h3
  exact le_of_mul_le_mul_right this hp
