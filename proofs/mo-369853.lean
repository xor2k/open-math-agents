import OMAStatements.S_mo_369853

open scoped BigOperators

private theorem norm_scaled_sum_le (a : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n, ‖a n‖ ≤ M) {x : ℕ} (hx : 0 < x) (p n : ℕ) (hpn : p * n ≤ x) :
    ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Finset.Icc 1 n, a (p * k)‖ ≤ M := by
  have hsum : ‖∑ k ∈ Finset.Icc 1 n, a (p * k)‖ ≤ (n : ℝ) * M := calc
    _ ≤ ∑ k ∈ Finset.Icc 1 n, ‖a (p * k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, M := Finset.sum_le_sum fun k _ => ha (p * k)
    _ = _ := by simp
  have hx_real : 0 < (x : ℝ) := by exact_mod_cast hx
  have hscale : (p : ℝ) / x * n ≤ 1 := by
    rw [div_mul_eq_mul_div₀, div_le_iff₀ hx_real, one_mul]
    exact_mod_cast hpn
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  calc
    _ ≤ (p : ℝ) / x * ((n : ℝ) * M) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ M := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left hM hscale

theorem OMA.solution : type_of% @OMA.S_mo_369853.main := by
  intro a M hM ha x Q hx hQ err
  have hmean : ‖(1 / (x : ℂ)) * ∑ k ∈ Finset.Icc 1 x, a k‖ ≤ M := by
    simpa only [Nat.cast_one, one_mul] using norm_scaled_sum_le a hM ha hx 1 x (by simp)
  have hterm (p : ℕ) :
      ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Finset.Icc 1 (x / p), a (p * k) -
        (1 / (x : ℂ)) * ∑ k ∈ Finset.Icc 1 x, a k‖ ≤ 2 * M := by
    have hmultiples := norm_scaled_sum_le a hM ha hx p (x / p) (Nat.mul_div_le x p)
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hmultiples hmean)
  have hfirst : err ≤ 2 * M * ((Nat.primeCounting Q : ℝ) / Q) := by
    dsimp only [err]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg Q)
    calc
      _ ≤ ∑ _p ∈ Q.primesLE, 2 * M := Finset.sum_le_sum fun p _ => hterm p
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting, mul_comm]
  refine ⟨hfirst, hfirst.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hM)
  have hQ_real : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hQ_pos : (0 : ℝ) < Q := zero_lt_one.trans hQ_real
  apply (div_le_iff₀ hQ_pos).2
  rw [add_mul, div_mul_cancel₀ _ hQ_pos.ne', div_mul_eq_mul_div₀]
  simpa only [Nat.floor_natCast] using Chebyshev.pi_le_log4_mul_div hQ_real
