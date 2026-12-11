import OMAStatements.S_mo_94727

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace OMA.SquareProof

open OMA.S_mo_94727

private theorem edge_cont (S : Square) (i : Fin 4) : Continuous (S.edgePoint i) := by
  unfold Square.edgePoint
  fun_prop

private theorem tangent_norm (S : Square) (i : Fin 4) : ‖S.edgeTangent i‖ = 1 := by
  fin_cases i <;> simp [Square.edgeTangent, S.norm_u, S.norm_v]

private theorem corner_null (S : Square) : S.lengthMeasure {S.corner} = 0 := by
  classical
  rw [Square.lengthMeasure, ← Measure.sum_fintype]
  rw [Measure.sum_apply _ (measurableSet_singleton S.corner)]
  have hzero (i : Fin 4) :
      Measure.map (S.edgePoint i) (volume.restrict (Icc 0 S.side)) {S.corner} = 0 := by
    rw [Measure.map_apply (edge_cont S i).measurable (measurableSet_singleton _)]
    by_cases h : ∃ t, S.edgePoint i t = S.corner
    · obtain ⟨t, ht⟩ := h
      apply measure_mono_null (t := {t})
      · intro s hs
        have he : S.edgePoint i s = S.edgePoint i t := (Set.mem_singleton_iff.mp hs).trans ht.symm
        have hv : (s - t) • S.edgeTangent i = 0 := by
          rw [sub_smul, sub_eq_zero]
          exact add_left_cancel he
        have hn := congrArg norm hv
        simpa [norm_smul, tangent_norm S i, sub_eq_zero] using hn
      · simp
    · have he : S.edgePoint i ⁻¹' {S.corner} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun t ht => h ⟨t, Set.mem_singleton_iff.mp ht⟩
      simp [he]
  simp [hzero]

private theorem edge_integral (S : Square) (i : Fin 4) {g : Plane → Plane}
    (hg : ContDiff ℝ 1 g) :
    (∫ t in Icc 0 S.side,
      inner ℝ (S.edgeTangent i) (fderiv ℝ g (S.edgePoint i t) (S.edgeTangent i))) =
      inner ℝ (S.edgeTangent i) (g (S.edgePoint i S.side)) -
        inner ℝ (S.edgeTangent i) (g (S.edgePoint i 0)) := by
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le S.side_pos.le]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => inner ℝ (S.edgeTangent i) (g (S.edgePoint i t)))
  · intro t _
    have hp : HasDerivAt (S.edgePoint i) (S.edgeTangent i) t := by
      change HasDerivAt (fun x : ℝ => S.edgeStart i + x • S.edgeTangent i) (S.edgeTangent i) t
      simpa only [id, one_smul, Pi.add_apply] using
        ((hasDerivAt_id t).smul_const (S.edgeTangent i)).const_add (S.edgeStart i)
    have hd := (hg.differentiable (by simp) (S.edgePoint i t)).hasFDerivAt
    have hc := hd.comp_hasDerivAt t hp
    exact (innerSL ℝ (S.edgeTangent i)).hasFDerivAt.comp_hasDerivAt t hc
  · apply Continuous.intervalIntegrable
    have hf := (hg.continuous_fderiv (by simp)).comp (edge_cont S i)
    exact (innerSL ℝ (S.edgeTangent i)).continuous.comp (hf.clm_apply continuous_const)

private theorem variation (S : Square) {g : Plane → Plane} (hg : ContDiff ℝ 1 g)
    (h0 : g S.corner = S.u) (hu : g (S.corner + S.side • S.u) = 0)
    (hv : g (S.corner + S.side • S.v) = 0)
    (huv : g ((S.corner + S.side • S.u) + S.side • S.v) = 0) :
    S.firstVariation g = -1 := by
  simp only [Square.firstVariation, edge_integral S _ hg, Fin.sum_univ_four]
  simp only [Square.edgePoint, Square.edgeStart, Square.edgeTangent, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  have hvu : g ((S.corner + S.side • S.v) + S.side • S.u) = 0 := by
    rwa [add_right_comm]
  have ho : inner ℝ S.v S.u = 0 := by rw [real_inner_comm, S.orthogonal]
  simp [h0, hu, hv, huv, hvu, ho, S.norm_u]

end OMA.SquareProof

open OMA.S_mo_94727 OMA.SquareProof

theorem OMA.solution : type_of% @OMA.S_mo_94727.main := by
  intro S
  rintro ⟨H, hH, heq⟩
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b (n : ℕ) : ContDiffBump S.corner :=
    ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  let g (n : ℕ) (x : Plane) : Plane := b n x • S.u
  have hdiff (n : ℕ) : ContDiff ℝ 1 (g n) := (b n).contDiff.smul contDiff_const
  have hcpt (n : ℕ) : HasCompactSupport (g n) :=
    (b n).hasCompactSupport.smul_right (f' := fun _ => S.u)
  have gone (n : ℕ) : g n S.corner = S.u := by
    have h : b n S.corner = 1 :=
      (b n).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos (hr n)).le)
    simp [g, h]
  have vanish (x : Plane) (hx : x ≠ S.corner) : ∀ᶠ n in atTop, g n x = 0 := by
    filter_upwards [hlim.eventually (gt_mem_nhds (dist_pos.mpr hx))] with n hn
    have hz : b n x = 0 := (b n).zero_of_le_dist (le_of_lt hn)
    simp [g, hz]
  have hu : S.corner + S.side • S.u ≠ S.corner := by
    intro h
    have hn : ‖S.side • S.u‖ = 0 := by simpa using congrArg (fun x => ‖x - S.corner‖) h
    simp [norm_smul, S.norm_u, S.side_pos.ne'] at hn
  have hv : S.corner + S.side • S.v ≠ S.corner := by
    intro h
    have hn : ‖S.side • S.v‖ = 0 := by simpa using congrArg (fun x => ‖x - S.corner‖) h
    simp [norm_smul, S.norm_v, S.side_pos.ne'] at hn
  have huv : (S.corner + S.side • S.u) + S.side • S.v ≠ S.corner := by
    intro h
    have hn := congrArg (inner ℝ S.u) h
    simp [inner_add_right, real_inner_smul_right, S.norm_u,
      S.orthogonal, S.side_pos.ne'] at hn
  let F (n : ℕ) (x : Plane) : ℝ := inner ℝ (g n x) (H x)
  have hF : Tendsto (fun n => ∫ x, F n x ∂S.lengthMeasure) atTop (𝓝 0) := by
    rw [← integral_zero (α := Plane) (μ := S.lengthMeasure) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖H x‖)
    · intro n
      exact (hdiff n).continuous.aestronglyMeasurable.inner hH.aestronglyMeasurable
    · exact hH.norm
    · intro n
      apply ae_of_all
      intro x
      have hb : ‖g n x‖ ≤ 1 := by
        simpa [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg (b n).nonneg, S.norm_u] using
          ((b n).le_one : b n x ≤ 1)
      exact (norm_inner_le_norm (g n x) (H x)).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
    · have hne : ∀ᵐ x ∂S.lengthMeasure, x ≠ S.corner := by
        rw [ae_iff]
        simpa using corner_null S
      filter_upwards [hne] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [vanish x hx] with n hn
      simp [F, hn]
  have hone : (fun n => ∫ x, F n x ∂S.lengthMeasure) =ᶠ[atTop] fun _ => (1 : ℝ) := by
    filter_upwards [vanish _ hu, vanish _ hv, vanish _ huv] with n hnu hnv hnuv
    have h := heq (g n) (hdiff n) (hcpt n)
    rw [variation S (hdiff n) (gone n) hnu hnv hnuv] at h
    change (∫ x, inner ℝ (g n x) (H x) ∂S.lengthMeasure) = 1
    linarith
  exact zero_ne_one (tendsto_nhds_unique hF (tendsto_const_nhds.congr' hone.symm))
