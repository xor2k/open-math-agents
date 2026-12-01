import OMAStatements.S_arxiv_2506_05036

open Filter OMA.S_arxiv_2506_05036
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_05036.main := by
  intro Θ hΘ hΘπ
  have hhalf_pos : 0 < Θ / 2 := half_pos hΘ
  have hhalf_lt : Θ / 2 < Real.pi / 2 := by linarith
  have htan : 0 < Real.tan (Θ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hhalf_pos hhalf_lt
  have hsmooth : ContDiff ℝ 1 (equalRadiusAngle Θ) := by
    unfold equalRadiusAngle
    exact (contDiff_const.div Real.contDiff_cosh fun t => (Real.cosh_pos t).ne').arctan
  refine ⟨hsmooth.contDiffOn, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have hcosh : Real.cosh a < Real.cosh b :=
      Real.cosh_strictMonoOn (Set.mem_Ici.mpr (le_of_lt ha))
        (Set.mem_Ici.mpr (le_of_lt hb)) hab
    exact Real.arctan_strictMono (div_lt_div_of_pos_left htan (Real.cosh_pos a) hcosh)
  · have hvalue : equalRadiusAngle Θ 0 = Θ / 2 := by
      simpa only [equalRadiusAngle, Real.cosh_zero, div_one] using
        Real.arctan_tan (x := Θ / 2) (by linarith [Real.pi_pos]) hhalf_lt
    rw [← hvalue]
    exact hsmooth.continuous.continuousAt.continuousWithinAt
  · have hcosh : Tendsto Real.cosh atTop atTop := by
      refine tendsto_atTop_mono (f := fun t => Real.exp t / 2) (fun t => ?_) ?_
      · rw [Real.cosh_eq]
        linarith [Real.exp_pos (-t)]
      · exact (tendsto_div_const_atTop_of_pos (by norm_num)).mpr Real.tendsto_exp_atTop
    have hquotient := hcosh.const_div_atTop (Real.tan (Θ / 2))
    unfold equalRadiusAngle
    simpa only [Function.comp_def, Real.arctan_zero] using
      (Real.continuous_arctan.continuousAt (x := 0)).tendsto.comp hquotient
