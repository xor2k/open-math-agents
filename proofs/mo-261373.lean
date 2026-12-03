import OMAStatements.S_mo_261373

open MeasureTheory Set

namespace OMA.S_mo_261373

private lemma convex_meanSpace {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (meanSpace ν) := by
  rintro μ₁ ⟨P₁, hP₁, hP₁ν, hP₁int, rfl⟩ μ₂ ⟨P₂, hP₂, hP₂ν, hP₂int, rfl⟩ a b ha hb hab
  refine ⟨ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [Measure.add_apply, Measure.smul_apply, measure_univ,
      ← ENNReal.ofReal_add ha hb, hab]⟩
  · exact fun s hs => by simp [Measure.add_apply, Measure.smul_apply, hP₁ν hs, hP₂ν hs]
  · exact (hP₁int.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hP₂int.smul_measure ENNReal.ofReal_ne_top)
  · have h := integral_add_measure
      (hP₁int.smul_measure (ENNReal.ofReal_ne_top (r := a)))
      (hP₂int.smul_measure (ENNReal.ofReal_ne_top (r := b)))
    simpa [id_def, integral_smul_measure, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb] using h

private lemma meanSpace_subset_convexSupport {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    meanSpace ν ⊆ convexSupport ν := by
  rintro μ ⟨P, hP, hPν, hPint, rfl⟩
  have hconv : Convex ℝ (convexSupport ν) := (convex_convexHull ℝ ν.support).closure
  have hae : ∀ᵐ x ∂P, x ∈ convexSupport ν := by
    have h0 : P ν.supportᶜ = 0 := hPν Measure.measure_compl_support
    filter_upwards [compl_mem_ae_iff.mpr h0] with x hx
    exact subset_closure (subset_convexHull ℝ ν.support (not_not.mp hx))
  exact hconv.integral_mem isClosed_closure hae hPint

private lemma support_subset_closure_meanSpace {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν] :
    ν.support ⊆ closure (meanSpace ν) := by
  intro x₀ hx₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hball_pos : 0 < ν (Metric.ball x₀ (ε / 2)) :=
    (Measure.mem_support_iff_forall x₀).mp hx₀ _ (Metric.ball_mem_nhds x₀ (half_pos hε))
  have hcover : Metric.ball x₀ (ε / 2) = ⋃ n, Metric.ball x₀ (ε / 2) ∩ spanningSets ν n := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  have hex : ∃ n, ν (Metric.ball x₀ (ε / 2) ∩ spanningSets ν n) ≠ 0 := by
    by_contra! hzero
    rw [hcover, measure_iUnion_null hzero] at hball_pos
    exact lt_irrefl 0 hball_pos
  rcases hex with ⟨n, hn⟩
  set A := Metric.ball x₀ (ε / 2) ∩ spanningSets ν n
  have hA0 : 0 < ν A := pos_iff_ne_zero.mpr hn
  have hAtop : ν A < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) (measure_spanningSets_lt_top ν n)
  have hAm : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_spanningSets ν n)
  set P : Measure (EuclideanSpace ℝ (Fin d)) := (ν A)⁻¹ • ν.restrict A
  have hPprob : IsProbabilityMeasure P := ⟨by
    simp only [P, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hA0.ne' hAtop.ne⟩
  have hPν : P ≪ ν := fun s hs => by
    simp [P, Measure.smul_apply, Measure.restrict_le_self.absolutelyContinuous hs]
  have hPae : ∀ᵐ x ∂P, x ∈ A := by
    rw [ae_iff]
    simp only [P, Measure.smul_apply, smul_eq_mul, mul_eq_zero, Measure.restrict_apply' hAm]
    right
    simp [Set.inter_def]
  have hPint : Integrable id P := by
    refine Integrable.mono' (integrable_const (‖x₀‖ + ε / 2)) aestronglyMeasurable_id ?_
    filter_upwards [hPae] with x hx
    have hdist : ‖x - x₀‖ < ε / 2 := Metric.mem_ball.mp hx.1
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + ε / 2 := by linarith
  refine ⟨∫ x, x ∂P, ⟨P, hPprob, hPν, hPint, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hconst : x₀ = ∫ _x, x₀ ∂P := by simp
  have hsub := integral_sub (integrable_const x₀) hPint
  dsimp [id_def] at hsub
  rw [hconst, ← hsub]
  calc ‖∫ x, (x₀ - x) ∂P‖
      ≤ ∫ x, ‖x₀ - x‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, (ε / 2) ∂P := by
        refine integral_mono_ae ((integrable_const x₀).sub hPint).norm (integrable_const _) ?_
        filter_upwards [hPae] with x hx
        rw [norm_sub_rev]
        exact le_of_lt (Metric.mem_ball.mp hx.1)
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

private lemma convexSupport_subset_closure_meanSpace {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν] :
    convexSupport ν ⊆ closure (meanSpace ν) :=
  closure_minimal (convexHull_min (support_subset_closure_meanSpace ν)
    (convex_meanSpace ν).closure) isClosed_closure

private lemma interior_convexSupport_subset_meanSpace {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν] :
    interior (convexSupport ν) ⊆ meanSpace ν := by
  intro y hy
  have hclosure : closure (meanSpace ν) = convexSupport ν :=
    subset_antisymm (closure_minimal (meanSpace_subset_convexSupport ν) isClosed_closure)
      (convexSupport_subset_closure_meanSpace ν)
  rw [← hclosure] at hy
  have hspan_cl : affineSpan ℝ (closure (meanSpace ν)) = ⊤ :=
    ((convex_meanSpace ν).closure.interior_nonempty_iff_affineSpan_eq_top).mp ⟨y, hy⟩
  have hspan : affineSpan ℝ (meanSpace ν) = ⊤ := by
    have hclosed : IsClosed (affineSpan ℝ (meanSpace ν) : Set (EuclideanSpace ℝ (Fin d))) :=
      (affineSpan ℝ (meanSpace ν)).closed_of_finiteDimensional
    have hsub : closure (meanSpace ν) ⊆ affineSpan ℝ (meanSpace ν) :=
      closure_minimal (subset_affineSpan ℝ (meanSpace ν)) hclosed
    have hle : affineSpan ℝ (closure (meanSpace ν)) ≤ affineSpan ℝ (meanSpace ν) :=
      (affineSpan_mono ℝ hsub).trans_eq (AffineSubspace.affineSpan_coe _)
    exact top_le_iff.mp (hspan_cl ▸ hle)
  have hint : (interior (meanSpace ν)).Nonempty :=
    ((convex_meanSpace ν).interior_nonempty_iff_affineSpan_eq_top).mpr hspan
  rw [(convex_meanSpace ν).interior_closure_eq_interior_of_nonempty_interior hint] at hy
  exact interior_subset hy

end OMA.S_mo_261373

theorem OMA.solution : type_of% @OMA.S_mo_261373.main := by
  intro d ν hν
  exact ⟨OMA.S_mo_261373.meanSpace_subset_convexSupport ν,
    OMA.S_mo_261373.convexSupport_subset_closure_meanSpace ν,
    OMA.S_mo_261373.interior_convexSupport_subset_meanSpace ν⟩
