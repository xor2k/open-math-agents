import OMAStatements.S_mo_64693
open OMA.S_mo_64693
open MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_64693.main := by
  intro R₁ f hR₁ hf hs
  obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ Plane R₁
  have hz' : z ∉ Metric.closedBall (0 : Plane) R₁ := by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz
  have hzero : f =ᶠ[nhds z] (fun _ => (0 : ℂ)) := by
    have hc : IsClosed (Metric.closedBall (0 : Plane) R₁) := Metric.isClosed_closedBall
    have hn : ∀ᶠ y in nhds z, y ∈ (Metric.closedBall (0 : Plane) R₁)ᶜ :=
      hc.isOpen_compl.mem_nhds hz'
    filter_upwards [hn] with y hy
    by_contra hne
    exact hy (hs (subset_closure (show y ∈ Function.support f from hne)))
  have ha : AnalyticOnNhd ℝ f (univ : Set Plane) := hf.analyticOnNhd
  have hb : AnalyticOnNhd ℝ (fun _ : Plane => (0 : ℂ)) univ :=
    contDiff_const.analyticOnNhd
  have hEq := ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_univ
    (mem_univ z) hzero
  have hf0 : f = 0 := funext fun y => hEq (mem_univ y)
  subst f
  refine ⟨1, zero_lt_one, ?_⟩
  intro R₂ hR₂
  refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
  intro ε hε x t hxt
  simp [oscillatoryIntegral] <;> positivity
