import OMAStatements.S_mse_4906692
import Mathlib

open Filter OMA.S_mse_4906692

theorem OMA.solution : type_of% @OMA.S_mse_4906692.main := by
  intro C s hC h
  have hnonneg (n : ℕ) : 0 ≤ term n := by
    unfold term
    positivity
  have hbound (n : ℕ) : term n ≤ (C ^ 2)⁻¹ * (n : ℝ) ^ (-(3 + 2 * s)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [term] using
        (show 0 ≤ (C ^ 2)⁻¹ * (0 : ℝ) ^ (-(3 + 2 * s)) by positivity)
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsquare : (C * (n : ℝ) ^ s) ^ 2 ≤ (Real.sin n) ^ 2 := by
      rw [← sq_abs (Real.sin n)]
      exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 (h n hn)
    have hdenom : C ^ 2 * (n : ℝ) ^ (3 + 2 * s) =
        (n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2 := by
      rw [Real.rpow_add hn', mul_pow, ← Real.rpow_mul_natCast hn'.le]
      rw [show (↑(2 : ℕ) : ℝ) = 2 by norm_num, mul_comm s 2, Real.rpow_ofNat]
      ring
    calc
      term n ≤ 1 / (C ^ 2 * (n : ℝ) ^ (3 + 2 * s)) := by
        unfold term
        rw [hdenom]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hsquare (by positivity))
      _ = (C ^ 2)⁻¹ * (n : ℝ) ^ (-(3 + 2 * s)) := by
        rw [one_div, mul_inv, Real.rpow_neg hn'.le]
  constructor
  · intro hs
    have hp : 0 < 3 + 2 * s := by linarith
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(3 + 2 * s))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
    exact squeeze_zero hnonneg hbound (by simpa using hpow.const_mul ((C ^ 2)⁻¹))
  · intro hs
    have hp : -(3 + 2 * s) < -1 := by linarith
    exact Summable.of_nonneg_of_le hnonneg hbound
      ((Real.summable_nat_rpow.mpr hp).mul_left ((C ^ 2)⁻¹))
