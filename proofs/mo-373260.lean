import OMAStatements.S_mo_373260

open OMA.S_mo_373260
open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_373260.main := by
  intro X _ _ _ _ M
  constructor
  · intro h
    let metric := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure X)
    apply IsSeqCompact.isCompact
    intro x hx
    have happrox (n : ℕ) := Metric.mem_closure_iff.1 (hx n) (1 / ((n : ℝ) + 1))
      (by positivity)
    choose y hy hxy using happrox
    obtain ⟨ν, φ, hφ, hlim⟩ := h y hy
    refine ⟨ν, isClosed_closure.mem_of_tendsto hlim
      (Eventually.of_forall fun n => subset_closure (hy (φ n))), φ, hφ, ?_⟩
    have hr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hdist : Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun n => (hxy n).le) hr
    have hsum : Tendsto (fun n => dist (x (φ n)) (y (φ n)) + dist (y (φ n)) ν)
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, add_zero] using
        (hdist.comp hφ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.1 hlim)
    exact tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle (x (φ n)) (y (φ n)) ν) hsum)
  · intro h μ hμ
    obtain ⟨ν, _, φ, hφ, hlim⟩ := h.isSeqCompact (fun n => subset_closure (hμ n))
    exact ⟨ν, φ, hφ, hlim⟩
