import OMAStatements.S_mo_259569
import Mathlib

open Real Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_259569.main := by
  set a : ℕ → ℝ := fun k => (2 : ℝ) ^ k * sin (π / 2 ^ k) with ha
  have hterm : ∀ n : ℕ, (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
      (1 - cos (π / 2 ^ (n + 1))) = a (n + 1) - a n := by
    intro n
    have h2 : π / 2 ^ n = 2 * (π / 2 ^ (n + 1)) := by rw [pow_succ]; field_simp
    simp only [ha]
    rw [h2, sin_two_mul]
    ring
  have hnn : ∀ n : ℕ, 0 ≤ (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
      (1 - cos (π / 2 ^ (n + 1))) := by
    intro n
    have hx : 0 ≤ π / 2 ^ (n + 1) := by positivity
    have hx2 : π / 2 ^ (n + 1) ≤ π := by
      apply div_le_self pi_pos.le; exact one_le_pow₀ (by norm_num)
    apply mul_nonneg
    · exact mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi hx hx2)
    · linarith [cos_le_one (π / 2 ^ (n + 1))]
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hs : ∀ N : ℕ, ∑ i ∈ Finset.range N, (2 : ℝ) ^ (i + 1) * sin (π / 2 ^ (i + 1)) *
      (1 - cos (π / 2 ^ (i + 1))) = a N := by
    intro N
    simp_rw [hterm]
    rw [Finset.sum_range_sub a N]
    simp [ha]
  simp_rw [hs]
  have h1 : Tendsto (fun k : ℕ => π / 2 ^ k) atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h := this.const_mul π
    simp only [mul_zero] at h
    refine h.congr (fun k => ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]
  have h2 := (continuous_sinc.tendsto 0).comp h1
  rw [sinc_zero] at h2
  have h3 := h2.const_mul π
  rw [mul_one] at h3
  refine h3.congr (fun k => ?_)
  simp only [Function.comp, ha]
  have hne : π / 2 ^ k ≠ 0 := by positivity
  rw [sinc_of_ne_zero hne]
  field_simp
