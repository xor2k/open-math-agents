import OMAStatements.S_mo_504227

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504227.main) := by
  intro h
  have velocityDeriv (y v : ℝ) :
      deriv (fun w : ℝ => Real.exp (y + w)) v = Real.exp (y + v) := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id v).const_add y).exp.deriv
  have valueDeriv (y v : ℝ) :
      deriv (fun z : ℝ => Real.exp (z + v)) y = Real.exp (y + v) := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id y).add_const v).exp.deriv
  obtain ⟨φ, hperiodic, hderiv⟩ := h (by
    refine ⟨fun y v => Real.exp (y + v), ?_, fun y v => Real.exp (y + v), ?_⟩
    · change ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.exp (p.1 + p.2))
      exact Real.contDiff_exp.comp (contDiff_fst.add contDiff_snd)
    · intro y v a
      refine ⟨Real.exp_ne_zero _, ?_⟩
      unfold OMA.S_mo_504227.EL
      simp only [velocityDeriv, valueDeriv]
      ring)
  have hzero (x : ℝ) : HasDerivAt (fun t => φ t - t) 0 x := by
    change HasDerivAt (φ - id) 0 x
    simpa only [sub_self] using (hderiv x).sub (hasDerivAt_id x)
  have heq := is_const_of_deriv_eq_zero (fun x => (hzero x).differentiableAt)
    (fun x => (hzero x).deriv) 1 0
  have hperiod : φ 1 = φ 0 := by simpa using hperiodic 0
  change φ 1 - 1 = φ 0 - 0 at heq
  linarith
