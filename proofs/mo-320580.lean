import OMAStatements.S_mo_320580

open MeasureTheory Filter
open scoped NNReal Topology ProbabilityTheory

namespace OMA.S_mo_320580

private noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

private instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

private def jump (ω : Bool) : ℝ := if ω then 3 else -3

-- adapted from `int_bool` in mo-248227.lean
private lemma integral_jump : ∫ ω, jump ω ∂coin = 0 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  norm_num [coin, jump, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]

private lemma abs_jump (ω : Bool) : |jump ω| = 3 := by
  cases ω <;> norm_num [jump]

private noncomputable def filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) where
  seq t := if t < 1 then ⊥ else inferInstance
  mono' s t h := by
    by_cases hs : s < 1
    · simp [hs]
    · have ht : ¬ t < 1 := fun ht => hs (h.trans_lt ht)
      simp [hs, ht]
  le' t := by by_cases ht : t < 1 <;> simp [ht]

private noncomputable def M (t : ℝ≥0) (ω : Bool) : ℝ := if t < 1 then 0 else jump ω

private noncomputable def L (t : ℝ≥0) (ω : Bool) : ℝ := if t ≤ 1 then 0 else jump ω

private noncomputable def A (t : ℝ≥0) (_ : Bool) : ℝ := if t < 1 then 0 else 3

private lemma adapted_M : StronglyAdapted filtration M := by
  intro t
  change StronglyMeasurable[filtration t] (fun ω => M t ω)
  by_cases ht : t < 1
  · simp only [M, ht, if_true]
    exact stronglyMeasurable_const
  · rw [show filtration t = (inferInstance : MeasurableSpace Bool) by simp [filtration, ht]]
    exact Measurable.of_discrete.stronglyMeasurable

private lemma martingale_M : Martingale M filtration coin := by
  refine ⟨adapted_M, fun s t hst => ?_⟩
  by_cases hs : s < 1
  · rw [show filtration s = ⊥ by simp [filtration, hs], condExp_bot]
    rw [show M s = fun _ => 0 by funext ω; simp [M, hs]]
    by_cases ht : t < 1
    · simp [M, ht]
    · simp [M, ht, integral_jump]
  · have ht : ¬ t < 1 := fun ht => hs (hst.trans_lt ht)
    have hM : M t = M s := by funext ω; simp [M, hs, ht]
    rw [hM, condExp_of_stronglyMeasurable (filtration.le s) (adapted_M s) Integrable.of_finite]

private lemma right_limit (t : ℝ≥0) (ω : Bool) :
    Tendsto (fun s => M s ω) (𝓝[Set.Ici t] t) (𝓝 (M t ω)) := by
  apply tendsto_const_nhds.congr'
  by_cases ht : t < 1
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
    exact by simp [M, ht, show s < 1 from hs]
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ici t) (a := t)] with s hs
    have hs' : ¬ s < 1 := fun h => ht (lt_of_le_of_lt hs h)
    simp [M, ht, hs']

private lemma left_limit (t : ℝ≥0) (ω : Bool) :
    Tendsto (fun s => M s ω) (𝓝[Set.Iio t] t) (𝓝 (L t ω)) := by
  apply tendsto_const_nhds.congr'
  by_cases ht : t ≤ 1
  · filter_upwards [self_mem_nhdsWithin (s := Set.Iio t) (a := t)] with s hs
    have hs' : s < 1 := lt_of_lt_of_le hs ht
    simp [M, L, ht, hs']
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge ht))] with s hs
    have hs' : ¬ s < 1 := not_lt_of_ge (le_of_lt hs)
    simp [M, L, ht, hs']

private lemma predictable_A : IsStronglyPredictable filtration A := by
  let : MeasurableSpace (ℝ≥0 × Bool) := filtration.predictable
  have hfst : Measurable (Prod.fst : ℝ≥0 × Bool → ℝ≥0) := by
    apply measurable_of_Ioi
    intro t
    have ht : MeasurableSet[filtration.predictable] (Set.Ioi t ×ˢ (Set.univ : Set Bool)) :=
      measurableSet_predictable_Ioi_prod MeasurableSet.univ
    convert ht using 1
    ext p
    simp
  change StronglyMeasurable (fun p : ℝ≥0 × Bool => if p.1 < 1 then (0 : ℝ) else 3)
  exact (Measurable.ite (measurableSet_Iio.preimage hfst) measurable_const
    measurable_const).stronglyMeasurable

private lemma increasing_A (ω : Bool) : A 0 ω = 0 ∧ Monotone (fun t => A t ω) := by
  refine ⟨by norm_num [A], fun s t hst => ?_⟩
  by_cases hs : s < 1
  · by_cases ht : t < 1 <;> norm_num [A, hs, ht]
  · have ht : ¬ t < 1 := fun ht => hs (hst.trans_lt ht)
    simp [A, hs, ht]

private lemma variation_eq : largeVariation M L 1 = A := by
  funext t ω
  rw [largeVariation, tsum_eq_single (1 : ℝ≥0)]
  · have h : |M 1 ω - L 1 ω| = 3 := by simpa [M, L] using abs_jump ω
    rw [h]
    by_cases ht : t < 1
    · simp [A, ht, not_le_of_gt ht]
    · norm_num [A, ht, le_of_not_gt ht]
  · intro s hs
    obtain hs | hs := lt_or_gt_of_ne hs
    · simp [M, L, hs, hs.le]
    · simp [M, L, not_lt_of_gt hs, not_le_of_gt hs]

end OMA.S_mo_320580

theorem OMA.solution : type_of% @OMA.S_mo_320580.main := by
  open OMA.S_mo_320580 in
  refine ⟨coin, inferInstance, filtration, M, L, A, martingale_M, right_limit, left_limit,
    predictable_A, increasing_A, ?_, ?_⟩
  · rw [variation_eq, sub_self]
    exact martingale_zero ℝ filtration coin
  · rw [variation_eq]
    exact ae_of_all _ fun ω => by simpa [M, L, abs_jump] using (show (2 : ℝ) < 3 by norm_num)
