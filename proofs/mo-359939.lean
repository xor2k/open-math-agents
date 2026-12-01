import OMAStatements.S_mo_359939

open OMA.S_mo_359939

private theorem harmonicConst (c : ℂ) : Harm (fun _ => c) := by
  refine ⟨contDiff_const, ?_⟩
  intro p
  simp [dx, dy]

private theorem exactZero : ExactForm (0 : Coeff) := by
  refine ⟨0, contDiff_const, ?_⟩
  funext p
  simp [db, dx, dy]

/-- The constant coefficient `-1` is the Dolbeault derivative of `(x,y) ↦ -2x`. -/
private theorem exactNegOne : ExactForm (-1 : Coeff) := by
  refine ⟨fun p => (-2 : ℂ) * (p.1 : ℂ), ?_, ?_⟩
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)
  · funext p
    have hx : deriv (fun t : ℝ => (-2 : ℂ) * (t : ℂ)) p.1 = -2 := by
      exact ((hasDerivAt_const_mul (x := (p.1 : ℂ)) (-2 : ℂ)).comp_ofReal).deriv
    change (deriv (fun t : ℝ => (-2 : ℂ) * (t : ℂ)) p.1 +
      Complex.I * deriv (fun _ : ℝ => (-2 : ℂ) * (p.1 : ℂ)) p.2) / 2 = -1
    rw [hx, deriv_const, mul_zero, add_zero]
    norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359939.main) := by
  have smoothZero : Smooth (0 : Coeff) := contDiff_const
  have harmonicZero : Harm (0 : Coeff) := harmonicConst 0
  have harmonicOne : Harm (1 : Coeff) := harmonicConst 1
  rintro (decomposition | representatives)
  · obtain ⟨_, _, unique⟩ := decomposition 0 smoothZero
    have hzero := unique (0, 0) ⟨exactZero, harmonicZero, by simp⟩
    have hone := unique (-1, 1) ⟨exactNegOne, harmonicOne, by simp⟩
    exact zero_ne_one (congrArg Prod.snd (hzero.trans hone.symm))
  · obtain ⟨_, _, unique⟩ := representatives 0 smoothZero
    have hzero := unique 0 ⟨harmonicZero, by simpa using exactZero⟩
    have hone := unique 1 ⟨harmonicOne, by simpa using exactNegOne⟩
    exact zero_ne_one (hzero.trans hone.symm)
