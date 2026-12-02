import OMAStatements.S_mo_216152

open MeasureTheory Set

-- adapted from `complexPlace_mellin` in ERH.extended_riemann_hypothesis.R1.H2.R2.H1.lean
private theorem exponential_hasMellin {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun x => (↑(b * Real.exp (-(b * x))) : ℂ)) s
      ((b : ℂ) ^ (1 - s) * Complex.Gamma s) := by
  let g (x : ℝ) : ℂ := Real.exp (-x)
  have hg : MellinConvergent g s := by
    simpa only [MellinConvergent, g, smul_eq_mul, mul_comm] using
      (Complex.GammaIntegral_convergent hs)
  have hm : mellin g s = Complex.Gamma s := by
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral_eq_mellin]
  have hscaled := (MellinConvergent.comp_mul_left hb).mpr hg
  simp only [Complex.ofReal_mul]
  change HasMellin (fun x => (b : ℂ) • g (b * x)) s _
  refine ⟨hscaled.const_smul (b : ℂ), ?_⟩
  rw [mellin_const_smul, mellin_comp_mul_left g s hb, hm, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hb.ne'),
    Complex.cpow_one]

theorem OMA.solution : type_of% @OMA.S_mo_216152.main := by
  intro a c ha
  let b : ℝ := a ^ (-c)
  have hb : 0 < b := Real.rpow_pos_of_pos ha _
  refine ⟨fun x => b * Real.exp (-(b * x)), ?_, ?_⟩
  · refine ⟨by fun_prop, fun x _ => mul_nonneg hb.le (Real.exp_pos _).le, ?_, ?_⟩
    · have h := (integrableOn_Ioi_comp_mul_left_iff (fun x => Real.exp (-x)) 0 hb).mpr
          (by simpa only [mul_zero] using integrableOn_exp_neg_Ioi 0)
      exact h.const_mul b
    · rw [integral_const_mul]
      simpa only [smul_eq_mul, mul_zero, integral_exp_neg_Ioi_zero] using
        integral_comp_mul_left_Ioi' (fun x => Real.exp (-x)) 0 hb
  · intro s hs
    have hpow : (b : ℂ) ^ (1 - s) = (a : ℂ) ^ ((c : ℂ) * (s - 1)) := by
      rw [show (c : ℂ) * (s - 1) = ((-c : ℝ) : ℂ) * (1 - s) by
        push_cast
        ring, Complex.cpow_mul_ofReal_nonneg ha.le]
    simpa only [HasMellin, hpow] using exponential_hasMellin hb hs
