import OMAStatements.S_mo_510131

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_510131.main := by
  dsimp only
  refine ⟨by simp, ?_, ?_, ?_⟩
  · exact (contDiff_fst.mul (contDiff_snd.add contDiff_const)).contDiffOn
  · intro t x ht _
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 t ht.ne'), ?_⟩
    have hd : HasDerivAt (fun y : ℝ => t * (y + 1)) t x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).add_const 1).const_mul t
    rw [hd.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro y
    exact mul_comm t y
  · rintro ⟨ε, hε, u, hu, hu0, hroot⟩
    have hlim : Tendsto u (𝓝[Ioo 0 ε] 0) (𝓝 (u 0)) :=
      (hu 0 ⟨le_rfl, hε⟩).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Ico_self)
    have heq : u =ᶠ[𝓝[Ioo 0 ε] 0] fun _ => (-1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hzero : t * (u t + 1) = 0 := hroot t (Ioo_subset_Ico_self ht)
      have hsum : u t + 1 = 0 := (mul_eq_zero.mp hzero).resolve_left ht.1.ne'
      linarith
    have := left_nhdsWithin_Ioo_neBot hε
    have hneg : u 0 = -1 := tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds heq
    rw [hu0] at hneg
    norm_num at hneg
