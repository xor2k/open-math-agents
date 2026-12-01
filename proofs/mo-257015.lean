import OMAStatements.S_mo_257015

open OMA.S_mo_257015

private theorem graph_decide {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graph (fun i j => decide (G.Adj i j)) = G := by
  ext i j
  simp only [graph, SimpleGraph.fromRel_adj, decide_eq_true_eq]
  exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm, fun h => ⟨h.ne, Or.inl h⟩⟩

private theorem good_iff_srg {n d : ℕ} (m : Mask n) (G : SimpleGraph (Fin n))
    (inst : DecidableRel G.Adj) (hG : graph m = G) :
    Good d m ↔ @SimpleGraph.IsSRGWith (Fin n) _ G inst n d 0 1 := by
  let canonical : DecidableRel (graph m).Adj := inferInstance
  subst G
  rw [Subsingleton.elim inst canonical]
  clear inst
  constructor
  · rintro ⟨hDegree, hAdj, hNonadj⟩
    exact ⟨Fintype.card_fin n, hDegree, hAdj, fun _ _ hne => hNonadj _ _ hne⟩
  · intro h
    exact ⟨h.regular, h.of_adj, fun _ _ hne => h.of_not_adj hne⟩

theorem OMA.solution : type_of% @OMA.S_mo_257015.main := by
  change search 3250 57 = true ↔
    ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj), G.IsSRGWith 3250 57 0 1
  unfold search
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨m, hm⟩
    let inst : DecidableRel (graph m).Adj := inferInstance
    exact ⟨graph m, inst, (good_iff_srg m (graph m) inst rfl).mp hm⟩
  · rintro ⟨G, inst, hG⟩
    let m : Mask 3250 := fun i j => decide (G.Adj i j)
    exact ⟨m, (good_iff_srg m G inst (graph_decide G)).mpr hG⟩
