import OMAStatements.S_mo_116177

open OMA.S_mo_116177

lemma OMA.mo116177_log_bound (z : ℂ) (k m : ℕ) (hz : z ≠ 0) :
    (Complex.log (z ^ k + (m : ℂ))).re ≤
      (Complex.log ((Complex.ofReal ‖z‖) ^ k + (m : ℂ))).re := by
  classical
  have hp : 0 ≤ ‖z‖ ^ k := pow_nonneg (norm_nonneg z) k
  have hcast : (Complex.ofReal ‖z‖) ^ k + (m : ℂ) =
      Complex.ofReal (‖z‖ ^ k + (m : ℝ)) := by
    simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_natCast]
  simp only [Complex.log_re, hcast,
    Complex.norm_of_nonneg (add_nonneg hp (Nat.cast_nonneg m))]
  by_cases h : z ^ k + (m : ℂ) = 0
  · have hm : m ≠ 0 := by
      intro hm
      apply pow_ne_zero k hz
      simpa only [hm, Nat.cast_zero, add_zero] using h
    have hmNat : 1 ≤ m := by omega
    have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmNat
    rw [h, norm_zero, Real.log_zero]
    exact Real.log_nonneg (hmReal.trans (le_add_of_nonneg_left hp))
  · apply Real.log_le_log (norm_pos_iff.mpr h)
    calc
      ‖z ^ k + (m : ℂ)‖ ≤ ‖z ^ k‖ + ‖(m : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ ^ k + (m : ℝ) := by rw [Complex.norm_pow, Complex.norm_natCast]

theorem OMA.solution : type_of% @OMA.S_mo_116177.main := by
  intro y hy alpha halpha
  apply Filter.Eventually.of_forall
  intro n theta
  have hnorm :
      ‖Complex.exp ((xi alpha n : ℂ) + (theta : ℂ) * Complex.I)‖ =
        Real.exp (xi alpha n) := by
    rw [Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_exp, Complex.ofReal_re]
  simp only [H, Complex.re_sum]
  apply Finset.sum_le_sum
  intro k hk
  simpa only [hnorm, Complex.ofReal_exp] using
    OMA.mo116177_log_bound
      (Complex.exp ((xi alpha n : ℂ) + (theta : ℂ) * Complex.I))
      k (k - 1) (Complex.exp_ne_zero _)
