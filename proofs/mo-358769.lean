import OMAStatements.S_mo_358769

open Complex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358769.main) := by
  intro proposed
  let a : ℂ := 1 / 2
  let h (w : ℂ) : ℂ := exp (a * w)
  let period : ℂ := 2 * (Real.pi : ℂ) * I
  have hh : DifferentiableOn ℂ h {w | w.re < 0} := by
    change DifferentiableOn ℂ (fun w : ℂ => exp (a * w)) _
    fun_prop
  have monodromy (w : ℂ) (_ : w.re < 0) : h (w + period) = exp (a * period) * h w := by
    simp only [h, mul_add, exp_add]
    exact mul_comm _ _
  have half_period_exp : exp (a * period) = -1 := by
    have half_period : a * period = (Real.pi : ℂ) * I := by
      dsimp [a, period]
      ring
    rw [half_period, exp_pi_mul_I]
  have extension : ∃ (g : ℂ → ℂ) (r : ℝ), MeromorphicAt g 0 ∧ 0 < r ∧ r ≤ 1 ∧
      ∀ w : ℂ, ‖exp w‖ < r → h w = exp (a * w) * g (exp w) := by
    refine ⟨fun _ => 1, 1, analyticAt_const.meromorphicAt, zero_lt_one, le_rfl, ?_⟩
    intro w _
    simp [h]
  obtain ⟨f, m, r, -, hr, hr_one, formula⟩ := (proposed a h hh monodromy).mp extension
  have hr_half : 0 < r / 2 := half_pos hr
  let w : ℂ := log ((r / 2 : ℝ) : ℂ)
  have hw_exp : exp w = ((r / 2 : ℝ) : ℂ) :=
    exp_log (ofReal_ne_zero.mpr hr_half.ne')
  have hw_small : ‖exp w‖ < r := by
    rw [hw_exp, norm_real, Real.norm_of_nonneg hr_half.le]
    exact half_lt_self hr
  have hw_re : w.re < 0 := by
    apply Real.exp_lt_one_iff.mp
    simpa only [norm_exp] using hw_small.trans_le hr_one
  have exp_shift : exp (w + period) = exp w := by
    rw [exp_add, show exp period = 1 from exp_two_pi_mul_I, mul_one]
  have h_shift : h (w + period) = h w := by
    rw [formula (w + period) (exp_shift ▸ hw_small), exp_shift, ← formula w hw_small]
  have sign_change := monodromy w hw_re
  rw [h_shift, half_period_exp, neg_one_mul] at sign_change
  exact exp_ne_zero (a * w) (CharZero.neg_eq_self_iff.mp sign_change.symm)
