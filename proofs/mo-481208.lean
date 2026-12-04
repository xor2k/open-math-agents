import OMAStatements.S_mo_481208
open OMA.S_mo_481208

theorem OMA.solution : type_of% @OMA.S_mo_481208.main := by
  classical
  intro m n DX DY DG hUniv hDom hCompl hUnion P W Q V M hClosed A f U T hGraph hU hDX hT hDY
  have hA : DX A := hDom A f hGraph
  let g : Space m → Space n := fun x => if x ∈ A then f x else 0
  have hg : GraphOn g Set.univ =
      GraphOn f A ∪ (Aᶜ ×ˢ ({0} : Set (Space n))) := by
    ext p
    rcases p with ⟨x, y⟩
    by_cases hx : x ∈ A <;> simp [GraphOn, g, hx]
  have hG : DG (GraphOn g Set.univ) := by
    rw [hg]
    exact hUnion _ _ hGraph (hCompl A hA)
  have hInsert : ∀ a ∈ insert A U, DX a := by
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact hA
    · exact hDX a ha
  obtain ⟨C, D, hC, hD, hM⟩ :=
    hClosed Set.univ g (insert A U) T isClosed_univ hUniv hG
      (hU.insert A) hInsert hT hDY
  obtain ⟨hFin, hCover, hSingle, hPair, hAdapt⟩ := hC
  let C' : Set (Set (Space m)) := {s ∈ C | s ⊆ A}
  refine ⟨C', D, ?_, hD, ?_⟩
  · refine ⟨hFin.subset (fun _ hs => hs.1), ?_, ?_, ?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
        exact hs.2 hxs
      · intro x hx
        have hxC : x ∈ ⋃₀ C := by
          rw [hCover]
          exact Set.mem_univ x
        obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hxC
        have hsA : s ⊆ A := by
          rcases hAdapt s hs A (Set.mem_insert _ _) with h | h
          · exact h
          · exact False.elim ((Set.disjoint_left.mp h) hxs hx)
        exact Set.mem_sUnion.mpr ⟨s, ⟨hs, hsA⟩, hxs⟩
    · intro s hs
      exact hSingle s hs.1
    · intro s hs t ht hst
      exact hPair s hs.1 t ht.1 hst
    · intro s hs a ha
      exact hAdapt s hs.1 a (Set.mem_insert_of_mem _ ha)
  · intro s hs
    have hg' : GraphOn g s = GraphOn f s := by
      ext p
      rcases p with ⟨x, y⟩
      by_cases hx : x ∈ s
      · simp [GraphOn, g, hx, hs.2 hx]
      · simp [GraphOn, hx]
    rw [← hg']
    exact hM s hs.1
