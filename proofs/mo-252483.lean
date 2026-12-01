import OMAStatements.S_mo_252483

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_252483.main := by
  intro t ht v
  -- As in alesia's answer to MathOverflow 252483, the energy bounds the exponential by one.
  have henergy : 0 ≤ ∫ s in 0..t, (v s)^2 :=
    intervalIntegral.integral_nonneg_of_forall ht.le (fun s ↦ sq_nonneg (v s))
  have hexp : Real.exp (-(∫ s in 0..t, (v s)^2) / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr henergy) (by norm_num))
  let weight (k : ℤ) := Real.exp (-((k : ℝ)^2) / (4*t))
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-(1 / (4*t)) * (n : ℝ)^2)) :=
    Real.summable_exp_nat_mul_of_ge
      (neg_neg_of_pos (by positivity)) (fun n ↦ by
        exact_mod_cast Nat.le_self_pow two_ne_zero n)
  have hsum : Summable weight := by
    have hexponent (x : ℝ) : -x^2 / (4*t) = -(1 / (4*t)) * x^2 := by ring
    apply Summable.of_nat_of_neg
    · simpa only [weight, Int.cast_natCast, hexponent] using hnat
    · simpa only [weight, Int.cast_neg, Int.cast_natCast, neg_sq, hexponent] using hnat
  have hpartial : weight 0 + weight 1 ≤ ∑' k, weight k := by
    simpa [weight, Finset.sum_insert, show (0 : ℤ) ≠ 1 by decide] using
      hsum.sum_le_tsum ({0, 1} : Finset ℤ) (fun k _ ↦ (Real.exp_pos _).le)
  have hzero : weight 0 = 1 := by simp [weight]
  have hone : 0 < weight 1 := Real.exp_pos _
  have htheta : 1 < ∑' k, weight k := by
    rw [hzero] at hpartial
    exact (lt_add_of_pos_right 1 hone).trans_le hpartial
  unfold OMA.S_mo_252483.circleDiagonal
  exact mul_lt_mul_of_pos_left (hexp.trans_lt htheta) (by positivity)
