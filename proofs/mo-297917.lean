import OMAStatements.S_mo_297917

/-!
The Baire category theorem rules out local compactness of the rationals. A measure on the
rationals is concentrated on points of positive singleton mass. At such a point of `S`,
continuity from above gives the same positive finite limit for the measures of the shrinking
closed balls and their intersections with `S`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

private lemma rat_not_locallyCompactSpace : ¬ LocallyCompactSpace ℚ := by
  intro h
  let : LocallyCompactSpace ℚ := h
  have hcover : (⋃ q : ℚ, ({q} : Set ℚ)) = univ := by
    ext q
    simp
  obtain ⟨q, hq⟩ := nonempty_interior_of_iUnion_of_closed
    (fun _ => isClosed_singleton) hcover
  simp at hq

private lemma ae_measure_singleton_ne_zero {X : Type*} [MeasurableSpace X] [Countable X]
    (μ : Measure X) : ∀ᵐ x ∂μ, μ {x} ≠ 0 := by
  simp only [ae_iff, not_not]
  let Z : Set X := {x | μ {x} = 0}
  change μ Z = 0
  have hZ : (⋃ z : Z, ({(z : X)} : Set X)) = Z := by
    rw [iUnion_singleton_eq_range, Subtype.range_coe]
  rw [← hZ]
  exact measure_iUnion_null fun z => z.2

private lemma tendsto_measure_closedBall {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ] (x : X) :
    Tendsto (fun r : ℝ => μ (closedBall x r)) (𝓝[>] 0) (𝓝 (μ {x})) := by
  obtain ⟨r, hr, hμr⟩ := (μ.finiteAt_nhds x).exists_mem_basis Metric.nhds_basis_closedBall
  simpa only [Metric.biInter_gt_closedBall, closedBall_zero, Function.comp_def] using
    (tendsto_measure_biInter_gt (μ := μ) (s := closedBall x) (a := 0)
      (fun _ _ => measurableSet_closedBall.nullMeasurableSet)
      (fun _ _ _ hij => closedBall_subset_closedBall hij) ⟨r, hr, hμr.ne⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297917.main) := by
  intro h
  obtain ⟨μ, hμ, S, hS, hfail⟩ := h ℚ rat_not_locallyCompactSpace
  let : IsLocallyFiniteMeasure μ := hμ
  apply hfail
  filter_upwards [ae_measure_singleton_ne_zero μ] with x hx hxS
  have hnum := tendsto_measure_closedBall (μ.restrict S) x
  simp_rw [Measure.restrict_apply' hS, singleton_inter_of_mem hxS] at hnum
  have hfin : μ {x} ≠ ∞ := (isCompact_singleton.measure_lt_top (μ := μ)).ne
  simpa only [ENNReal.div_self hx hfin] using
    ENNReal.Tendsto.div hnum (Or.inr hx) (tendsto_measure_closedBall μ x) (Or.inl hfin)
