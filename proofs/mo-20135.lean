import OMAStatements.S_mo_20135

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_20135.main := by
  intro V G g
  rw [SimpleGraph.le_egirth]
  constructor
  · intro h s hs v w hw
    let e : G.induce (s : Set V) ↪g G := Embedding.induce _
    have hg : (g : ℕ∞) ≤ (w.length : ℕ∞) := by
      simpa only [Walk.length_map] using h (e v) (w.map e.toHom) (hw.map e.injective)
    have hlen : w.length ≤ s.card := by
      simpa [List.length_tail, Walk.length_support] using hw.support_nodup.length_le_card
    exact (not_le_of_gt (hlen.trans_lt hs)) (ENat.natCast_le_natCast.mp hg)
  · intro h v w hw
    classical
    by_contra! hshort
    let s := w.support.tail.toFinset
    have hs : s.card < g := by
      simpa only [s, List.toFinset_card_of_nodup hw.support_nodup, List.length_tail,
        Walk.length_support, Nat.add_sub_cancel, ENat.natCast_lt_natCast] using hshort
    have hsupport : ∀ x ∈ w.support, x ∈ (s : Set V) := by
      intro x hx
      change x ∈ w.support.tail.toFinset
      rw [List.mem_toFinset]
      rcases (w.mem_support_iff.mp hx) with rfl | hx
      · exact w.end_mem_tail_support hw.not_nil
      · exact hx
    -- As in arxiv-1911.02332, the induced walk maps back to the original cycle.
    apply h s hs (w.induce (s : Set V) hsupport)
    apply Walk.IsCycle.of_map (f := (Embedding.induce (G := G) (s : Set V)).toHom)
    rwa [Walk.map_induce]
