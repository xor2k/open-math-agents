import OMAStatements.S_mo_273131

open OMA.S_mo_273131

private noncomputable def signCharacter (_ n : ℤ) : ℂ := (-1 : ℂ) ^ n

private lemma signCharacter_frame :
    ∃ u : ℂ → ℂ, Continuous u ∧ (∀ z, u z ≠ 0) ∧ EquivFn signCharacter u := by
  refine ⟨fun z => Complex.exp ((z.im : ℂ) * (Real.pi * Complex.I)), ?_,
    fun _ => Complex.exp_ne_zero _, ?_⟩
  · exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp Complex.continuous_im).mul_const _)
  · intro z m n
    have him : (z + m + n * Complex.I).im = z.im + n := by
      simp [Complex.add_im, Complex.mul_im]
    dsimp only
    rw [him, Complex.ofReal_add, Complex.ofReal_intCast, add_mul, Complex.exp_add,
      Complex.exp_int_mul, Complex.exp_pi_mul_I, signCharacter]
    exact mul_comm _ _

private lemma signCharacter_noSection : ¬ HasSection signCharacter := by
  rintro ⟨f, hf, hequiv, hne⟩
  -- The norm is lattice-periodic, so its values on the unit square give a global bound.
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hb : Bornology.IsBounded (Set.range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    let w : ℂ := ⟨Int.fract z.re, Int.fract z.im⟩
    have hw : w + (⌊z.re⌋ : ℤ) + (⌊z.im⌋ : ℤ) * Complex.I = z := by
      apply Complex.ext <;> simp [w, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    have hw_mem : w ∈ Metric.closedBall (0 : ℂ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 2 := by
          change |Int.fract z.re| + |Int.fract z.im| ≤ 2
          rw [abs_of_nonneg (Int.fract_nonneg _), abs_of_nonneg (Int.fract_nonneg _)]
          linarith [Int.fract_lt_one z.re, Int.fract_lt_one z.im]
    calc
      ‖f z‖ = ‖f w‖ := by
        rw [← hw, hequiv, norm_mul, signCharacter, Complex.norm_zpow]
        simp
      _ ≤ C := hC w hw_mem
  apply hne
  funext z
  have hconst := hf.apply_eq_apply_of_bounded hb (z + Complex.I) z
  have hsign : f (z + Complex.I) = -f z := by
    simpa [signCharacter] using hequiv z 0 1
  exact CharZero.neg_eq_self_iff.mp (hsign.symm.trans hconst)

theorem OMA.solution : type_of% @OMA.S_mo_273131.main := by
  constructor
  · refine ⟨fun _ => 1, differentiable_const _, by simp [EquivFn], ?_⟩
    intro h
    exact one_ne_zero (congrFun h 0)
  · refine ⟨signCharacter, ?_, signCharacter_frame, signCharacter_noSection⟩
    intro m n p q
    exact zpow_add₀ (neg_ne_zero.mpr one_ne_zero) n q
