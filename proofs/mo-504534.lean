import OMAStatements.S_mo_504534

open Set Filter
open scoped Topology

private def innerLayer (r : ℝ) : Set ℝ :=
  {x ∈ Ioo 0 2 | 0 < Metric.infDist x (frontier (Ioo 0 2)) ∧
    Metric.infDist x (frontier (Ioo 0 2)) < r}

private theorem distance_to_endpoints {x : ℝ} (hx : x ∈ Ioo 0 2) :
    Metric.infDist x ({0, 2} : Set ℝ) = min x (2 - x) := by
  rw [← singleton_union, Metric.infDist, Metric.infEDist_union,
    Metric.infEDist_singleton, Metric.infEDist_singleton,
    ENNReal.toReal_min (edist_ne_top _ _) (edist_ne_top _ _)]
  simp only [← dist_edist, Real.dist_eq, sub_zero, abs_of_pos hx.1,
    abs_of_neg (sub_neg.mpr hx.2), neg_sub]

private theorem innerLayer_eq {r : ℝ} (hr : r < 1) :
    innerLayer r = Ioo 0 r ∪ Ioo (2 - r) 2 := by
  ext x
  simp only [innerLayer, mem_ofPred_eq, mem_union,
    frontier_Ioo (by norm_num : (0 : ℝ) < 2)]
  by_cases hx : x ∈ Ioo (0 : ℝ) 2
  · rw [distance_to_endpoints hx, lt_min_iff, min_lt_iff]
    simp only [mem_Ioo] at hx ⊢
    grind
  · simp only [mem_Ioo] at hx ⊢
    grind

private theorem innerLayer_card {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    (frontier (innerLayer r)).ncard = 4 := by
  have hright : 2 - r < 2 := by linarith
  have hgap : r < 2 - r := by linarith
  have hfrontier : frontier (innerLayer r) = ({0, r, 2 - r, 2} : Set ℝ) := by
    rw [innerLayer_eq hs, (isOpen_Ioo.union isOpen_Ioo).frontier_eq,
      closure_union, closure_Ioo hr.ne, closure_Ioo hright.ne]
    ext x
    simp only [Set.mem_sdiff, mem_union, mem_Icc, mem_Ioo, mem_insert_iff, mem_singleton_iff]
    grind
  rw [hfrontier]
  norm_num [hr.ne, (hr.trans hgap).ne, hgap.ne, (hgap.trans hright).ne, hright.ne]

/-- The two components of a sufficiently thin inner layer contribute two endpoints each. -/
theorem OMA.solution : type_of% @OMA.S_mo_504534.main := by
  have hab : (0 : ℝ) < 2 := by norm_num
  refine ⟨0, 2, hab, ?_⟩
  let f : ℝ → ℝ := fun r ↦ ((frontier (innerLayer r)).ncard : ℝ)
  change ¬ Tendsto f (𝓝[Ioi 0] 0) (𝓝 ((frontier (Ioo (0 : ℝ) 2)).ncard : ℝ))
  rw [frontier_Ioo hab, ncard_pair hab.ne]
  intro h
  have hsmall : Iio (1 : ℝ) ∈ 𝓝[Ioi 0] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hfour : f =ᶠ[𝓝[Ioi 0] 0] fun _ ↦ (4 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hs
    change ((frontier (innerLayer r)).ncard : ℝ) = 4
    norm_num [innerLayer_card hr hs]
  have hlimit : Tendsto f (𝓝[Ioi 0] 0) (𝓝 (4 : ℝ)) :=
    (tendsto_congr' hfour).2 tendsto_const_nhds
  have heq := tendsto_nhds_unique hlimit h
  norm_num at heq
