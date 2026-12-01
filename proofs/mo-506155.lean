import OMAStatements.S_mo_506155

open OMA.S_mo_506155
open Set

open scoped Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_506155.main := by
  intro a b y₀ hab f T k hT hk hcontract
  let start : Set.Icc a b := ⟨a, le_rfl, hab⟩
  let ev (u : Paths a b) : ℝ := u start - y₀
  have hev : Continuous ev := (continuous_eval_const start).sub continuous_const
  have hzero (u : Paths a b) : ev (T u) = 0 := by
    change T u start - y₀ = 0
    rw [hT, show (start : ℝ) = a from rfl, ODE.picard_apply₀, sub_self]
  -- The reciprocal of the initial-value error, extended by zero, defines a closed graph.
  let graph (u : Paths a b) : Paths a b × ℝ := (u, (ev u)⁻¹)
  have hmul : Continuous (fun p : Paths a b × ℝ => ev p.1 * p.2) :=
    (hev.comp continuous_fst).mul continuous_snd
  have hrange : range graph =
      {p | ev p.1 * p.2 = 1} ∪ ({p | ev p.1 = 0} ∩ {p | p.2 = 0}) := by
    ext ⟨u, r⟩
    change (∃ v, graph v = (u, r)) ↔ ev u * r = 1 ∨ (ev u = 0 ∧ r = 0)
    constructor
    · rintro ⟨v, hv⟩
      have heq : v = u := congrArg Prod.fst hv
      subst v
      have hr : (ev u)⁻¹ = r := congrArg Prod.snd hv
      by_cases h : ev u = 0
      · exact Or.inr ⟨h, by simpa [h] using hr.symm⟩
      · exact Or.inl (hr ▸ mul_inv_cancel₀ h)
    · rintro (h | ⟨h, hr⟩)
      · exact ⟨u, Prod.ext rfl (eq_inv_of_mul_eq_one_right h).symm⟩
      · refine ⟨u, Prod.ext rfl ?_⟩
        change (ev u)⁻¹ = r
        simp [h, hr]
  have hclosed : IsClosed (range graph) := by
    rw [hrange]
    exact (isClosed_eq hmul continuous_const).union
      ((isClosed_eq (hev.comp continuous_fst) continuous_const).inter
        (isClosed_eq continuous_snd continuous_const))
  let m := MetricSpace.induced graph (fun _ _ h => congrArg Prod.fst h) inferInstance
  have hInduces : @IsUniformInducing _ _ m.toUniformSpace inferInstance graph :=
    @IsUniformInducing.mk _ _ m.toUniformSpace inferInstance graph rfl
  have hGraph : @Continuous _ _ m.toUniformSpace.toTopologicalSpace inferInstance graph :=
    continuous_induced_dom (f := graph)
  have hComplete : @CompleteSpace _ m.toUniformSpace :=
    (@completeSpace_iff_isComplete_range _ _ m.toUniformSpace inferInstance graph
      hInduces).2 hclosed.isComplete
  refine ⟨m, hComplete, ?_, ?_⟩
  · have hId : @Continuous _ _ m.toUniformSpace.toTopologicalSpace inferInstance id :=
      @Continuous.comp _ _ _ m.toUniformSpace.toTopologicalSpace inferInstance inferInstance
        graph Prod.fst continuous_fst hGraph
    refine lt_of_le_of_ne ((@continuous_id_iff_le _ _ _).mp hId) ?_
    -- The initial-value fibre is open in the graph topology.
    intro heq
    have hOldGraph : Continuous graph :=
      (congrArg (fun t => @Continuous _ _ t inferInstance graph) heq).mp hGraph
    have hConst : Continuous (ContinuousMap.const (Set.Icc a b) : ℝ → Paths a b) :=
      ContinuousMap.continuous_const'
    have hopen := isOpen_lt (hmul.comp (hOldGraph.comp hConst))
      (continuous_const (y := (1 : ℝ)))
    apply not_isOpen_singleton y₀
    convert hopen using 1
    ext r
    change r = y₀ ↔ (r - y₀) * (r - y₀)⁻¹ < 1
    by_cases hr : r = y₀
    · simp [hr]
    · simp [hr, mul_inv_cancel₀ (sub_ne_zero.mpr hr)]
  · refine ⟨hk, (@lipschitzWith_iff_dist_le_mul _ _ m.toPseudoMetricSpace
      m.toPseudoMetricSpace k T).2 ?_⟩
    intro u v
    change dist (graph (T u)) (graph (T v)) ≤ (k : ℝ) * dist (graph u) (graph v)
    simp only [graph, Prod.dist_eq, hzero, inv_zero, dist_self, max_eq_left dist_nonneg]
    exact (hcontract u v).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) k.coe_nonneg)
