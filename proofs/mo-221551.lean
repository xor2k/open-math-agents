import OMAStatements.S_mo_221551

open OMA.S_mo_221551

private theorem exists_send_edge {a b u v : V} (hab : a ≠ b) (huv : u ≠ v) :
    ∃ g : G, act g a = u ∧ act g b = v := by
  let σ : Equiv.Perm V := Equiv.swap a u
  have ha : σ a = u := Equiv.swap_apply_left a u
  have hb : u ≠ σ b := ha ▸ σ.injective.ne hab
  refine ⟨(1, σ.trans (Equiv.swap (σ b) v)), ?_, ?_⟩
  · change Equiv.swap (σ b) v (σ a) = u
    rw [ha, Equiv.swap_apply_of_ne_of_ne hb huv]
  · exact Equiv.swap_apply_left (σ b) v

theorem OMA.solution : type_of% @OMA.S_mo_221551.main := by
  classical
  have dist_le_one (u v : V) : Γ.dist u v ≤ 1 := by
    rw [SimpleGraph.dist_top]
    split_ifs <;> decide
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, ?_, SimpleGraph.connected_top,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g u v
    change (g.2 u ≠ g.2 v) ↔ u ≠ v
    exact not_congr g.2.injective.eq_iff
  · intro a b u n _
    apply Set.finite_coe_iff.mp
    let encode (p : {p : Γ.Walk u u | p.IsCycle ∧ p.length = n ∧ s(a, b) ∈ p.edges}) :
        List.Vector V (n + 1) :=
      ⟨p.val.support, p.val.length_support.trans (congrArg (· + 1) p.property.2.1)⟩
    exact Finite.of_injective encode fun p q h =>
      Subtype.ext (SimpleGraph.Walk.ext_support (congrArg Subtype.val h))
  · refine ⟨1, fun a b c d => ?_⟩
    have := dist_le_one a c
    have := dist_le_one b d
    omega
  · constructor
    · exact ⟨Finset.univ, fun v => ⟨v, Finset.mem_univ _, 1, rfl⟩⟩
    · refine ⟨Finset.univ.filter (fun e : V × V => Γ.Adj e.1 e.2), ?_, ?_⟩
      · exact fun e he => (Finset.mem_filter.mp he).2
      · exact fun u v huv => ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩,
          1, rfl, rfl⟩
  · intro h
    exact (SimpleGraph.not_cliqueFree_iff_top_isContained (G := Γ) 3).mpr
      (SimpleGraph.IsContained.refl Γ) (h.isAcyclic.cliqueFree le_rfl)
  · refine ⟨0, 1, by decide, ?_⟩
    exact Set.infinite_of_injective_forall_mem
      (f := fun z : Multiplicative ℤ => ((z, 1) : G))
      (fun _ _ h => congrArg Prod.fst h) (fun _ => ⟨rfl, rfl⟩)
  · intro H hconn hverts hadj
    obtain ⟨a, ha⟩ := hconn.nonempty
    have hall (u : V) : u ∈ H.verts := by
      simpa only [act, Equiv.swap_apply_left] using hverts (1, Equiv.swap a u) a ha
    have h01 : (0 : V) ≠ 1 := by decide
    have : Nontrivial H.verts :=
      ⟨⟨⟨0, hall 0⟩, ⟨1, hall 1⟩, fun h => h01 (congrArg Subtype.val h)⟩⟩
    obtain ⟨b, hab⟩ := hconn.preconnected.exists_adj_of_nontrivial ⟨a, ha⟩
    apply top_unique
    refine ⟨fun u _ => hall u, ?_⟩
    intro u v huv
    obtain ⟨g, hgu, hgv⟩ :=
      exists_send_edge (H.adj_sub hab).ne (SimpleGraph.Subgraph.top_adj.mp huv).ne
    simpa only [hgu, hgv] using hadj g a b hab
  · refine ⟨2, fun u v p hp hgeo => ?_⟩
    have := dist_le_one u v
    omega
