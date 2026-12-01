import OMAStatements.S_mo_272806

open MeasureTheory ProbabilityTheory unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_272806.main := by
  intro V _ H p
  let U : Set (Sym2 V) := Sym2.diagSetᶜ \ H.edgeSet
  let μ := setBernoulli U p
  let addEdges : Set (Sym2 V) → SimpleGraph V := fun s => H ⊔ SimpleGraph.fromEdgeSet s
  let extraEdges : SimpleGraph V → Set (Sym2 V) := fun G => G.edgeSet \ H.edgeSet
  have hAdd : Measurable addEdges := by
    rw [SimpleGraph.measurable_iff_adj]
    intro u v
    simp only [addEdges, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
    fun_prop
  have hExtra : Measurable extraEdges := by
    refine measurable_set_iff.2 fun e => ?_
    simp only [extraEdges, Set.mem_sdiff]
    exact ((measurable_set_mem e).comp SimpleGraph.measurable_edgeSet).and measurable_const
  refine ⟨μ.map addEdges, Measure.isProbabilityMeasure_map hAdd.aemeasurable, ?_, ?_⟩
  · -- adapted from `measurableSet_finset_subset` in arxiv-1902.03207.R1.H1.lean
    have hContains : MeasurableSet {G : SimpleGraph V | H ≤ G} := by
      have hEvent : {G : SimpleGraph V | H ≤ G} = ⋂ e ∈ H.edgeSet, {G | e ∈ G.edgeSet} := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, ← SimpleGraph.edgeSet_subset_edgeSet,
          Set.subset_def]
      rw [hEvent]
      exact MeasurableSet.biInter (Set.to_countable _) fun e _ =>
        ((measurable_set_mem e).comp SimpleGraph.measurable_edgeSet).setOf
    exact (ae_map_iff hAdd.aemeasurable hContains).2 (ae_of_all μ fun _ => le_sup_left)
  · change (μ.map addEdges).map extraEdges = μ
    rw [Measure.map_map hExtra hAdd]
    calc
      μ.map (extraEdges ∘ addEdges) = μ.map id := by
        apply Measure.map_congr
        filter_upwards [setBernoulli_ae_subset (u := U) (p := p)] with s hs
        change (H ⊔ SimpleGraph.fromEdgeSet s).edgeSet \ H.edgeSet = s
        rw [SimpleGraph.edgeSet_sup, Set.union_sdiff_left, SimpleGraph.edgeSet_fromEdgeSet]
        rw [sdiff_eq_left.mpr (Set.disjoint_left.mpr fun _ he => (hs he).1)]
        exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun _ he => (hs he).2)
      _ = μ := Measure.map_id
