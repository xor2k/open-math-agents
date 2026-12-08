import OMAStatements.S_mo_374964

open OMA.S_mo_374964 MeasureTheory Set Filter Topology

namespace OMA_Helpers

private theorem zero_kernel : isLocalKernel (fun _ => 0) := by
  refine ⟨integrable_zero _ _ _, ?_⟩
  intro f hf _ hs
  have ha : AnalyticOnNhd ℝ f univ := contDiff_omega_iff_analyticOnNhd.mp hf
  let z : Plane := axis 0
  have hz : ‖z‖ = 1 := by
    change ‖PiLp.single 2 (β := fun _ : Fin 2 => ℝ) 0 1‖ = 1
    simp
  have hzd : z ∉ disk := by
    simp [disk, Metric.mem_ball, hz]
    norm_num
  have he : f =ᶠ[𝓝 z] 0 :=
    Filter.Eventually.mono ((isClosed_tsupport f).isOpen_compl.mem_nhds
      (show z ∉ tsupport f from fun h => hzd (hs h)))
      (fun x hx => image_eq_zero_of_notMem_tsupport hx)
  have h0 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) he (mem_univ (0 : Plane))
  simpa using h0.symm

private theorem no_continuous_cancellation {H : Plane → ℝ} (hH : ContinuousOn H disk)
    (he : (fun _ : Plane => (0 : ℝ)) =ᵐ[volume.restrict disk]
      (fun x => fundamental x + H x)) : False := by
  let U : Set Plane := disk ∩ ({0} : Set Plane)ᶜ
  have ho : IsOpen disk := Metric.isOpen_ball
  have hU : IsOpen U := ho.inter isClosed_singleton.isOpen_compl
  have hw : Continuous (fun x : Plane => 1 + x 0) :=
    continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hcf : ContinuousOn (fun x => fundamental x + H x) U := by
    apply ContinuousOn.add _ (hH.mono inter_subset_left)
    intro x hx
    have hx0 : x ≠ 0 := hx.2
    exact ((hw.continuousAt.mul (continuous_norm.continuousAt.log
      (norm_ne_zero_iff.mpr hx0))).div_const _).continuousWithinAt
  have hEq : EqOn (fun _ : Plane => (0 : ℝ)) (fun x => fundamental x + H x) U :=
    Measure.eqOn_of_ae_eq (he.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)))
      continuousOn_const hcf (hU.interior_eq.symm ▸ subset_closure)
  have hzero : (0 : Plane) ∈ disk := Metric.mem_ball_self (by norm_num)
  have hnear : ∀ᶠ x : Plane in 𝓝[≠] 0, x ∈ U := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hzero), self_mem_nhdsWithin]
      with x hd hn
    exact ⟨hd, hn⟩
  have hh : Tendsto (fun x => -H x) (𝓝[≠] (0 : Plane)) (𝓝 (-H 0)) :=
    ((hH.continuousAt (ho.mem_nhds hzero)).fun_neg.tendsto).mono_left nhdsWithin_le_nhds
  have hfin : Tendsto fundamental (𝓝[≠] (0 : Plane)) (𝓝 (-H 0)) := by
    apply hh.congr'
    filter_upwards [hnear] with x hx
    exact (eq_neg_of_add_eq_zero_left (hEq hx).symm).symm
  have hwlim : Tendsto (fun x : Plane => 1 + x 0) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hw.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : Plane)) (s := ({0} : Set Plane)ᶜ))
  have hlog : Tendsto (fun x : Plane => Real.log ‖x‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have hbot : Tendsto fundamental (𝓝[≠] (0 : Plane)) atBot :=
    (Tendsto.pos_mul_atBot zero_lt_one hwlim hlog).atBot_div_const
      (mul_pos two_pos Real.pi_pos)
  exact not_tendsto_nhds_of_tendsto_atBot hbot _ hfin

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374964.main) := by
  intro h
  obtain ⟨H, hH, he⟩ := h.2.2.1 (fun _ => 0) OMA_Helpers.zero_kernel
  exact OMA_Helpers.no_continuous_cancellation hH.continuousOn he
