import OMAStatements.S_mo_79198

open SimpleGraph OMA.S_mo_79198

/-- A path in a connected subgraph closes to a cycle with an edge outside the subgraph.
    adapted from `close_path_isPiece` in proofs/Erdos184.erdos_184.variants.covering.lean -/
private lemma girth_sub_one_le_dist {V : Type*} {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.Connected) {u v : V} (hGuv : G.Adj u v)
    (hTuv : ¬ T.Adj u v) : G.girth - 1 ≤ T.dist u v := by
  obtain ⟨p, hp, hlen⟩ := hT.exists_path_of_dist v u
  have hedge : s(u, v) ∉ (p.mapLe hTG).edges := by
    rw [Walk.edges_mapLe_eq_edges]
    exact fun he => hTuv (p.edges_subset_edgeSet he)
  have hc := (Walk.cons_isCycle_iff (p.mapLe hTG) hGuv).2
    ⟨(Walk.isPath_mapLe hTG).2 hp, hedge⟩
  have hg := G.girth_le_length hc
  rw [Walk.length_cons, Walk.length_mapLe, hlen, dist_comm] at hg
  omega

theorem OMA.solution : type_of% @OMA.S_mo_79198.main := by
  intro V _ G hG
  classical
  let := Fintype.ofFinite G.edgeSet
  unfold minStretch
  refine le_csInf ?_ ?_
  · obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    exact ⟨_, T, hTG, hT, rfl⟩
  · rintro s ⟨T, hTG, hT, rfl⟩
    let := Fintype.ofFinite T.edgeSet
    have hsubset : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hTG
    have hcardTree : T.edgeFinset.card = Fintype.card V - 1 := by
      have h := hT.card_edgeFinset
      omega
    have hcardGraph : G.edgeFinset.card = Nat.card G.edgeSet := by
      rw [edgeFinset_card, Nat.card_eq_fintype_card]
    have hsumTree : ∑ e ∈ T.edgeFinset, edgeDistance T e = T.edgeFinset.card := by
      rw [← Nat.mul_one T.edgeFinset.card]
      apply Finset.sum_const_nat
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        exact dist_eq_one_iff_adj.mpr (mem_edgeFinset.mp he)
    have hsumOther :
        (G.girth - 1) * (G.edgeFinset \ T.edgeFinset).card ≤
          ∑ e ∈ G.edgeFinset \ T.edgeFinset, edgeDistance T e := by
      calc
        _ = ∑ _e ∈ G.edgeFinset \ T.edgeFinset, (G.girth - 1) := by
          simp [Nat.mul_comm]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro e he
          obtain ⟨heG, heT⟩ := Finset.mem_sdiff.mp he
          induction e using Sym2.inductionOn with
          | _ u v =>
            exact girth_sub_one_le_dist hTG hT.connected (mem_edgeFinset.mp heG)
              (fun h => heT (mem_edgeFinset.mpr h))
    rw [← hcardTree, ← hcardGraph, ← Finset.card_sdiff_of_subset hsubset]
    calc
      _ ≤ (∑ e ∈ G.edgeFinset \ T.edgeFinset, edgeDistance T e) +
            ∑ e ∈ T.edgeFinset, edgeDistance T e := by
        rw [hsumTree, add_comm T.edgeFinset.card]
        exact Nat.add_le_add_right hsumOther _
      _ = _ := Finset.sum_sdiff hsubset
