import OMAStatements.S_mo_236613

open SimpleGraph OMA.S_mo_236613

private theorem singletonTree {V : Type} (G : SimpleGraph V) (v : V) :
    (G.singletonSubgraph v).coe.IsTree ∧
      ∃ r : (G.singletonSubgraph v).verts,
        ∀ x : (G.singletonSubgraph v).verts, (G.singletonSubgraph v).coe.edist r x = 0 := by
  refine ⟨⟨Subgraph.connected_iff'.mp Subgraph.singletonSubgraph_connected,
    IsAcyclic.of_subsingleton⟩, ⟨v, by simp⟩, ?_⟩
  intro x
  exact edist_eq_zero_iff.mpr (Subsingleton.elim _ _)

private theorem edgeTree {V : Type} {G : SimpleGraph V} {v w : V} (h : G.Adj v w) :
    (G.subgraphOfAdj h).coe.IsTree ∧
      ∃ r : (G.subgraphOfAdj h).verts,
        ∀ x : (G.subgraphOfAdj h).verts, (G.subgraphOfAdj h).coe.edist r x ≤ 1 := by
  refine ⟨⟨Subgraph.connected_iff'.mp (Subgraph.subgraphOfAdj_connected h), ?_⟩,
    ⟨v, by simp⟩, ?_⟩
  · apply IsAcyclic.of_card_le_two
    rw [ENat.card_coe_set_eq, subgraphOfAdj_verts, Set.encard_pair h.ne]
  · rintro ⟨x, hx⟩
    simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    apply edist_le_one_iff_adj_or_eq.mpr
    rcases hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (subgraphOfAdj_adj_self h)

theorem OMA.solution : type_of% @OMA.S_mo_236613.main := by
  intro V G vs es hvs hes
  have vertex_mem (v : V) : G.singletonSubgraph v ∈ vs.map G.singletonSubgraph :=
    List.mem_map_of_mem (hvs v)
  have vertex_verts (v : V) : v ∈ (G.singletonSubgraph v).verts := by simp
  refine ⟨⟨?_, ?_, ?_⟩, by simp [edgeCover], ?_⟩
  · intro H hH
    rcases List.mem_append.mp hH with hH | hH
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hH
      obtain ⟨ht, r, hr⟩ := singletonTree G v
      exact ⟨ht, r, fun x => (hr x).le.trans zero_le⟩
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hH
      exact edgeTree e.property
  · intro v
    exact ⟨G.singletonSubgraph v, List.mem_append_left _ (vertex_mem v), vertex_verts v⟩
  · intro v w h
    rcases hes v w h with he | he
    · exact ⟨G.subgraphOfAdj h, List.mem_append_right _ (List.mem_map_of_mem he),
        subgraphOfAdj_adj_self h⟩
    · exact ⟨G.subgraphOfAdj h.symm, List.mem_append_right _ (List.mem_map_of_mem he),
        (subgraphOfAdj_adj_self h.symm).symm⟩
  · constructor
    · rintro ⟨L, hL⟩
      apply eq_bot_iff_forall_not_adj.mpr
      intro v w h
      obtain ⟨H, hH, hadj⟩ := hL.2.2 v w h
      obtain ⟨_, r, hr⟩ := hL.1 H hH
      have eq_root (x : H.verts) : r = x :=
        edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (hr x))
      exact hadj.coe.ne ((eq_root _).symm.trans (eq_root _))
    · intro hG
      refine ⟨vs.map G.singletonSubgraph, ?_, ?_, ?_⟩
      · intro H hH
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hH
        obtain ⟨ht, r, hr⟩ := singletonTree G v
        exact ⟨ht, r, fun x => (hr x).le⟩
      · intro v
        exact ⟨G.singletonSubgraph v, vertex_mem v, vertex_verts v⟩
      · intro v w h
        exact (eq_bot_iff_forall_not_adj.mp hG v w h).elim
