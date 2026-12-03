import OMAStatements.S_mo_224714

open OMA.S_mo_224714
open Sym2

lemma mo224714_bridge_of_unique_neighbor {V : Type} {G : SimpleGraph V}
    {u v : V} (h : G.Adj u v) (unique : ∀ w, G.Adj u w → w = v) :
    G.IsBridge s(u, v) := by
  have walks (p : G.Walk u v) : s(u, v) ∈ p.edges := by
    have firstStep :
        ∃ w, ∃ hw : G.Adj u w, ∃ q : G.Walk w v, p = .cons hw q := by
      first
      | exact SimpleGraph.Walk.exists_eq_cons_of_ne h.ne p
      | revert h
        cases p with
        | nil =>
          intro h
          exact (h.ne rfl).elim
        | cons hw q =>
          intro _
          exact ⟨_, hw, q, rfl⟩
    obtain ⟨w, hw, q, rfl⟩ := firstStep
    obtain rfl : w = v := unique w hw
    simp [SimpleGraph.Walk.edges_cons]
  first
  | exact SimpleGraph.isBridge_iff_forall_walk_mem_edges.mpr walks
  | exact SimpleGraph.isBridge_iff_adj_and_forall_walk_mem_edges.mpr ⟨h, walks⟩
  | exact SimpleGraph.isBridge_iff_adj_and_forall_walk_mem_edges.mpr walks

theorem OMA.solution : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  constructor
  · let G := (completeBipartiteGraph A B).induce (treePart a)
    let c : treePart (B := B) a := ⟨Sum.inl a, by simp [treePart]⟩
    have vertices (v : treePart (B := B) a) :
        v = c ∨ ∃ b : B, v.val = Sum.inr b := by
      rcases v with ⟨v, hv⟩
      cases v with
      | inl x =>
        left
        apply Subtype.ext
        change (Sum.inl x : A ⊕ B) = Sum.inl a
        simpa [treePart] using hv
      | inr b =>
        exact Or.inr ⟨b, rfl⟩
    have leaf (v : treePart (B := B) a) (hv : v ≠ c)
        (w : treePart (B := B) a) (h : G.Adj v w) : w = c := by
      rcases vertices w with hw | ⟨b, hb⟩
      · exact hw
      · obtain ⟨d, hd⟩ := (vertices v).resolve_left hv
        change (completeBipartiteGraph A B).Adj v.val w.val at h
        simp [completeBipartiteGraph, hd, hb] at h
    change G.IsTree
    apply (SimpleGraph.isTree_iff G).mpr
    constructor
    · have reaches (v : treePart (B := B) a) : G.Reachable c v := by
        rcases vertices v with hv | ⟨b, hb⟩
        · exact hv.symm ▸ SimpleGraph.Reachable.refl c
        · apply SimpleGraph.Adj.reachable
          change (completeBipartiteGraph A B).Adj (Sum.inl a) v.val
          simp [completeBipartiteGraph, hb]
      apply (SimpleGraph.connected_iff G).mpr
      exact ⟨fun v w => (reaches v).symm.trans (reaches w), ⟨c⟩⟩
    · apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
      intro v w h
      by_cases hv : v = c
      · rw [hv] at h ⊢
        have hw : w ≠ c := h.ne.symm
        have swap : s(c, w) = s(w, c) := by
          first
          | exact Sym2.eq_swap
          | exact Sym2.mk_prod_swap_eq
        rw [swap]
        exact mo224714_bridge_of_unique_neighbor h.symm (leaf w hw)
      · exact mo224714_bridge_of_unique_neighbor h
          (fun x hx => (leaf v hv x hx).trans (leaf v hv w h).symm)
  · intro x hx y hy
    cases x with
    | inr b =>
      exact (hx (by simp [treePart])).elim
    | inl x =>
      cases y with
      | inr b =>
        exact (hy (by simp [treePart])).elim
      | inl y =>
        simp [completeBipartiteGraph]
