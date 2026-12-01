import OMAStatements.S_mo_42771

open SimpleGraph

/-- A walk from inside a set to outside it contains an edge crossing the cut
(adapted from `exists_crossing_of_walk` in Erdos59.erdos_59.variants.c4.lean). -/
private theorem exists_crossing_edge {V : Type*} {G : SimpleGraph V} (S : Set V)
    {x y : V} (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧ s(a, b) ∈ p.edgeSet := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c hab q ih =>
    rw [Walk.edgeSet_cons]
    by_cases hb : b ∈ S
    · obtain ⟨u, hu, v, hv, huv, he⟩ := ih hb hy
      exact ⟨u, hu, v, hv, huv, Set.mem_insert_of_mem _ he⟩
    · exact ⟨a, hx, b, hb, hab, Set.mem_insert _ _⟩

theorem OMA.solution : type_of% @OMA.S_mo_42771.main := by
  classical
  intro V G I target htarget p _ hdisjoint S hSI
  let internal (v : S) : I := ⟨v.1, hSI v.2⟩
  have hcross (v : S) :
      ∃ e : {e : Sym2 V // ∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧ e = s(a, b)},
        e.1 ∈ (p (internal v)).edgeSet := by
    have hout : target (internal v) ∉ S := fun h => htarget (internal v) (hSI h)
    obtain ⟨a, ha, b, hb, hab, he⟩ := exists_crossing_edge S (p (internal v)) v.2 hout
    exact ⟨⟨s(a, b), a, ha, b, hb, hab, rfl⟩, he⟩
  choose edge hedge using hcross
  refine ⟨⟨edge, ?_⟩⟩
  intro v w heq
  by_contra hne
  have hneI : internal v ≠ internal w := fun h =>
    hne (Subtype.ext (congrArg (fun u : I => u.1) h))
  exact Set.disjoint_left.mp (hdisjoint hneI) (hedge v) (heq.symm ▸ hedge w)
