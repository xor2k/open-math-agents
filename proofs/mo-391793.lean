import OMAStatements.S_mo_391793

open OMA.S_mo_391793

theorem OMA.solution : type_of% @OMA.S_mo_391793.main := by
  intro n hn
  have hz : riemannZeta (-2 * (n : ℂ)) = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := riemannZeta_neg_two_mul_nat_add_one k
    push_cast
    exact this
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set s0 : ℂ := 2 * n + 1 with hs0
  have hs0Gamma : ∀ m : ℕ, s0 ≠ -m := by
    intro m h
    have h' := congrArg Complex.re h
    rw [hs0] at h'
    simp at h'
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hs0one : s0 ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    rw [hs0] at h'
    simp at h'
    linarith
  obtain ⟨P', hP⟩ : ∃ P', HasDerivAt
      (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s) P' s0 :=
    ⟨_, (((hasDerivAt_id' s0).neg.const_cpow (c := 2 * (Real.pi : ℂ))
      (Or.inl (mul_ne_zero two_ne_zero hpi))).const_mul 2).mul
      (Complex.differentiableAt_Gamma s0 hs0Gamma).hasDerivAt⟩
  have hC : HasDerivAt (fun s : ℂ => Complex.cos ((Real.pi : ℂ) * s / 2))
      (-Complex.sin ((Real.pi : ℂ) * s0 / 2) * ((Real.pi : ℂ) * 1 / 2)) s0 :=
    (((hasDerivAt_id' s0).const_mul (Real.pi : ℂ)).div_const 2).ccos
  have hZ := (differentiableAt_riemannZeta hs0one).hasDerivAt
  have hF := (hP.mul hC).mul hZ
  have hpt : (1 : ℂ) - (-2 * n) = s0 := by rw [hs0]; ring
  have hsub : HasDerivAt (fun t : ℂ => 1 - t) (-1) (-2 * (n : ℂ)) :=
    (hasDerivAt_id' _).const_sub 1
  rw [← hpt] at hF
  have hG := hF.comp (-2 * (n : ℂ)) hsub
  have hev : ∀ᶠ t in nhds (-2 * (n : ℂ)), t.re < -1 := by
    have hre : (-2 * (n : ℂ)).re < -1 := by
      simp
      linarith
    exact (Complex.continuous_re.tendsto _).eventually (eventually_lt_nhds hre)
  have hEq : riemannZeta =ᶠ[nhds (-2 * (n : ℂ))]
      ((fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s) ∘ (fun t : ℂ => 1 - t)) := by
    filter_upwards [hev] with t ht
    have h1 : ∀ m : ℕ, 1 - t ≠ -m := by
      intro m h
      have h' := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at h'
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
    have h2 : 1 - t ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re] at h'
      linarith
    have key := riemannZeta_one_sub h1 h2
    rw [sub_sub_cancel] at key
    rw [key]
    rfl
  have hD := hG.congr_of_eventuallyEq hEq
  rw [hpt] at hD
  have harg : (Real.pi : ℂ) * s0 / 2 = n * Real.pi + Real.pi / 2 := by rw [hs0]; ring
  have hcosn : Complex.cos (n * Real.pi) = (-1) ^ n := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (Real.cos_nat_mul_pi n)
    push_cast at h
    exact h
  have hcos0 : Complex.cos ((Real.pi : ℂ) * s0 / 2) = 0 := by
    rw [harg, Complex.cos_add_pi_div_two, Complex.sin_nat_mul_pi, neg_zero]
  have hsin0 : Complex.sin ((Real.pi : ℂ) * s0 / 2) = (-1) ^ n := by
    rw [harg, Complex.sin_add_pi_div_two, hcosn]
  have hGam : Complex.Gamma s0 = ((2 * n).factorial : ℂ) := by
    have e : s0 = ((2 * n : ℕ) : ℂ) + 1 := by rw [hs0]; push_cast; ring
    rw [e, Complex.Gamma_nat_eq_factorial]
  have hpow : (2 * (Real.pi : ℂ)) ^ (-s0) = ((2 * (Real.pi : ℂ)) ^ (2 * n + 1))⁻¹ := by
    have e : s0 = ((2 * n + 1 : ℕ) : ℂ) := by rw [hs0]; push_cast; ring
    rw [e, Complex.cpow_neg, Complex.cpow_natCast]
  have hval : (-1) ^ n * ((2 * n).factorial : ℂ) * riemannZeta s0 /
        (2 * (2 * (Real.pi : ℂ)) ^ (2 * n)) =
      ((P' * Complex.cos ((Real.pi : ℂ) * s0 / 2) +
        2 * (2 * (Real.pi : ℂ)) ^ (-s0) * Complex.Gamma s0 *
          (-Complex.sin ((Real.pi : ℂ) * s0 / 2) * ((Real.pi : ℂ) * 1 / 2))) * riemannZeta s0 +
        2 * (2 * (Real.pi : ℂ)) ^ (-s0) * Complex.Gamma s0 *
          Complex.cos ((Real.pi : ℂ) * s0 / 2) * deriv riemannZeta s0) * (-1) := by
    rw [hcos0, hsin0, hGam, hpow]
    field_simp
    ring
  have hfin : HasDerivAt riemannZeta
      ((-1) ^ n * ((2 * n).factorial : ℂ) * riemannZeta s0 /
        (2 * (2 * (Real.pi : ℂ)) ^ (2 * n))) (-2 * (n : ℂ)) := by
    rw [hval]
    exact hD
  refine ⟨hz, hfin, ?_⟩
  rw [hfin.deriv]
  have hz0 : riemannZeta s0 ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    rw [hs0]
    simp
  have hf : ((2 * n).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2pi : (2 * (Real.pi : ℂ)) ^ (2 * n) ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hf) hz0)
    (mul_ne_zero two_ne_zero h2pi)
