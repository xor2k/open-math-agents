import OMAStatements.S_arxiv_2608_01446

open OMA.S_arxiv_2608_01446

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_01446.main := by
  intro G N _ _ π hπ K hK
  choose e he_mem he_eq using hπ.isLocalHomeomorph
  obtain ⟨r₀, hr₀, hball⟩ :=
    lebesgue_number_lemma_of_metric (c := fun x => (e x).source)
      hK (fun x => (e x).open_source) (fun x _ => Set.mem_iUnion.mpr ⟨x, he_mem x⟩)
  refine ⟨r₀, hr₀, ?_⟩
  intro g hg r hr
  obtain ⟨i, hi⟩ := hball g hg
  have hsub : Metric.ball g r ⊆ (e i).source :=
    (Metric.ball_subset_ball hr.le).trans hi
  apply Topology.IsOpenEmbedding.isEmbedding
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact hπ.continuous.comp continuous_subtype_val
  · intro a b hab
    apply Subtype.ext
    apply (e i).injOn (hsub a.property) (hsub b.property)
    rw [← he_eq i]
    exact hab
  · exact hπ.isOpenMap.comp Metric.isOpen_ball.isOpenMap_subtype_val
