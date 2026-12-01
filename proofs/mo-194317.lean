import OMAStatements.S_mo_194317

theorem OMA.solution : type_of% @OMA.S_mo_194317.main := by
  have re_two_mul (s : ℂ) (hs : 1 / 2 < s.re) : 1 < (2 * s).re := by
    simp [Complex.mul_re]
    linarith
  refine ⟨fun s => 2 * riemannZeta (2 * s), fun s => 2 * completedRiemannZeta (2 * s),
    ?_, fun _ => rfl, ?_, ?_⟩
  · intro s hs
    change 2 * riemannZeta (2 * s) = ∑' n : ℕ, 2 / (((n : ℂ) + 1) ^ (2 : ℕ)) ^ s
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (re_two_mul s hs), ← tsum_mul_left]
    apply tsum_congr
    intro n
    have hpow : ((n : ℂ) + 1) ^ (2 * s) = (((n : ℂ) + 1) ^ (2 : ℕ)) ^ s := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_two] using
        Complex.natCast_cpow_natCast_mul (n + 1) 2 s
    rw [hpow, mul_one_div]
  · intro s hs
    change 2 * completedRiemannZeta (2 * s) = (2 * s).Gammaℝ * (2 * riemannZeta (2 * s))
    have h := re_two_mul s hs
    have hGamma := Complex.Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans h)
    rw [riemannZeta_def_of_ne_zero (Complex.ne_zero_of_one_lt_re h),
      mul_left_comm (2 * s).Gammaℝ, ← mul_div_assoc, mul_div_cancel_left₀ _ hGamma]
  · intro s
    change 2 * completedRiemannZeta (2 * (1 / 2 - s)) = 2 * completedRiemannZeta (2 * s)
    rw [show 2 * (1 / 2 - s) = 1 - 2 * s by ring, completedRiemannZeta_one_sub]
