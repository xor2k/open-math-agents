import OMAStatements.S_mo_313721

section

open OMA.S_mo_313721

private theorem edgeCount_add_length {V : Type*} (paths : List (List V))
    (hne : ∀ p ∈ paths, p ≠ []) :
    edgeCount paths + paths.length = paths.flatten.length := by
  induction paths with
  | nil => rfl
  | cons p paths ih =>
    have hp : 0 < p.length := List.length_pos_iff_ne_nil.mpr (hne p (by simp))
    have htail := ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))
    change (p.length - 1 + edgeCount paths) + (paths.length + 1) =
      (p ++ paths.flatten).length
    rw [List.length_append]
    omega

private theorem flatten_length {V : Type*} [Fintype V] {G : SimpleGraph V}
    {paths : List (List V)} (h : IsSpanningPathCollection G paths) :
    paths.flatten.length = Fintype.card V := by
  classical
  have huniv : paths.flatten.toFinset = Finset.univ := by
    ext v
    simp [h.2.2 v]
  rw [← List.toFinset_card_of_nodup h.2.1, huniv, Finset.card_univ]

theorem OMA.solution : type_of% @OMA.S_mo_313721.main := by
  intro V _ _ G
  have hcount (paths : List (List V)) (h : IsSpanningPathCollection G paths) :
      edgeCount paths + paths.length = Fintype.card V :=
    (edgeCount_add_length paths (fun p hp => (h.1 p hp).1)).trans (flatten_length h)
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  constructor
  · intro paths h
    have hpaths : paths ≠ [] := by
      rintro rfl
      simpa using h.2.2 (Classical.choice ‹Nonempty V›)
    have hlength := List.length_pos_iff_ne_nil.mpr hpaths
    have he := hcount paths h
    omega
  · constructor
    · rintro ⟨paths, h, he⟩
      have hsum := hcount paths h
      have hlength : paths.length = 1 := by omega
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlength
      exact ⟨p, (h.1 p (by simp)).2, by simpa using h.2⟩
    · rintro ⟨p, hp, hn, hall⟩
      have hne : p ≠ [] := by
        rintro rfl
        simpa using hall (Classical.choice ‹Nonempty V›)
      have h : IsSpanningPathCollection G [p] := by
        simpa [IsSpanningPathCollection] using
          (show (p ≠ [] ∧ p.IsChain G.Adj) ∧ p.Nodup ∧ ∀ v : V, v ∈ p from
            ⟨⟨hne, hp⟩, hn, hall⟩)
      refine ⟨[p], h, ?_⟩
      have hsum := hcount [p] h
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at hsum
      omega

end
