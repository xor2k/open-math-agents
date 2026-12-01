import OMAStatements.S_mo_76825

open SimpleGraph OMA.S_mo_76825

private theorem dist_le_length_of_avoids_edge {V : Type} (G : SimpleGraph V)
    {a b x y : V} (p : (G ⊔ edge a b).Walk x y) (hp : s(a, b) ∉ p.edges) :
    G.dist x y ≤ p.length := by
  have hEdges : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e he
    have h := p.edges_subset_edgeSet he
    rw [edgeSet_sup] at h
    rcases h with h | h
    · exact h
    · have heq : e = s(a, b) := edgeSet_edge_subset h
      exact (hp (heq ▸ he)).elim
  simpa only [Walk.length_transfer] using dist_le (p.transfer G hEdges)

/-- A trail uses the added edge at most once, so its length bounds one of the three candidates.
The induction is adapted from `walk_split_at_edge` in proofs/mo-499752.lean. -/
private theorem shortcutDistance_le_length {V : Type} (G : SimpleGraph V) (hG : G.Connected)
    {a b x y : V} (p : (G ⊔ edge a b).Walk x y) (hp : p.edges.Nodup) :
    shortcutDistance G.dist (a, b) x y ≤ p.length := by
  induction p with
  | nil => simp [shortcutDistance]
  | @cons x z y h p ih =>
      rw [Walk.edges_cons, List.nodup_cons] at hp
      rw [Walk.length_cons]
      rcases h with hxz | hxz
      · have hdist (t : V) : G.dist x t ≤ 1 + G.dist z t := by
          simpa only [dist_eq_one_iff_adj.mpr hxz] using hG.dist_triangle (u := x) (v := z) (w := t)
        have htail := ih hp.2
        simp only [shortcutDistance, min_le_iff] at htail ⊢
        rcases htail with h₀ | h₁ | h₂
        · exact Or.inl (by have := hdist y; omega)
        · exact Or.inr (Or.inl (by have := hdist a; omega))
        · exact Or.inr (Or.inr (by have := hdist b; omega))
      · have heq := ((adj_edge (s := a) (t := b)).mp hxz).1
        have htail := dist_le_length_of_avoids_edge G p (a := a) (b := b) (by
          simpa only [heq] using hp.1)
        rcases ((edge_adj a b x z).mp hxz).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (min_le_right ..).trans ((min_le_left ..).trans (by simpa [Nat.add_comm] using htail))
        · exact (min_le_right ..).trans ((min_le_right ..).trans (by simpa [Nat.add_comm] using htail))

private theorem shortcut_dist {V : Type} (G : SimpleGraph V) (hG : G.Connected)
    (uv : V × V) (hne : uv.1 ≠ uv.2) :
    (addShortcut G uv).dist = shortcutDistance G.dist uv := by
  obtain ⟨a, b⟩ := uv
  let H := G ⊔ edge a b
  have hle : G ≤ H := le_sup_left
  have hH := hG.mono hle
  have hab : H.Adj a b := Or.inr ((edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  funext x y
  change H.dist x y = shortcutDistance G.dist (a, b) x y
  apply le_antisymm
  · have hmon (s t : V) : H.dist s t ≤ G.dist s t := (hG s t).dist_anti hle
    have via {s t : V} (hst : H.Adj s t) : H.dist x y ≤ G.dist x s + 1 + G.dist t y := by
      calc
        H.dist x y ≤ H.dist x s + H.dist s y := hH.dist_triangle
        _ ≤ H.dist x s + (H.dist s t + H.dist t y) :=
          Nat.add_le_add_left hH.dist_triangle _
        _ ≤ G.dist x s + 1 + G.dist t y := by
          rw [dist_eq_one_iff_adj.mpr hst]
          have := hmon x s
          have := hmon t y
          omega
    exact le_min (hmon x y) (le_min (via hab) (via hab.symm))
  · obtain ⟨p, hp, hlen⟩ := hH.exists_path_of_dist x y
    exact hlen ▸ shortcutDistance_le_length G hG p hp.edges_nodup

theorem OMA.solution : type_of% @OMA.S_mo_76825.main := by
  intro V G hG shortcuts
  induction shortcuts generalizing G with
  | nil => intro _; rfl
  | cons uv shortcuts ih =>
      intro hne
      have hle : G ≤ addShortcut G uv := le_sup_left
      simp only [List.foldl_cons]
      rw [← shortcut_dist G hG uv (hne uv (List.mem_cons_self ..))]
      exact ih (addShortcut G uv) (hG.mono hle)
        (fun vw hvw => hne vw (List.mem_cons_of_mem _ hvw))
