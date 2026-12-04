import OMAStatements.S_mo_355818

open OMA.S_mo_355818

theorem OMA.solution : type_of% @OMA.S_mo_355818.main := by
  intro X instX ι V W J hVJ hJW hCover hW hCompact hClosed hPair
  have hJ : LocallyFinite J := hW.subset hJW
  have hMeet (i : ι) : {j | (J j ∩ J i).Nonempty}.Finite :=
    hJ.finite_nonempty_inter_compact (hCompact i)
  refine ⟨?_, hJ, hMeet, ?_⟩
  · intro x
    obtain ⟨i, hx⟩ := hCover x
    exact ⟨i, hVJ i hx⟩
  · intro i
    let S : Set ι := {j | j ≠ i ∧ (J j ∩ J i).Nonempty}
    have hS : S.Finite := by
      refine (hMeet i).subset ?_
      intro j hj
      change j ≠ i ∧ (J j ∩ J i).Nonempty at hj
      exact hj.2
    have hUnion : (⋃ j ∈ S, frontier (J i) ∩ frontier (J j)).Finite := by
      refine hS.biUnion (t := fun j => frontier (J i) ∩ frontier (J j)) ?_
      intro j hj
      change j ≠ i ∧ (J j ∩ J i).Nonempty at hj
      exact hPair i j (Ne.symm hj.1)
    refine hUnion.subset ?_
    intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨j, hji, hxij⟩ := hx
    have hxi : x ∈ J i := (hClosed i).frontier_subset hxij.1
    have hxj : x ∈ J j := (hClosed j).frontier_subset hxij.2
    have hj : j ∈ S := ⟨hji, ⟨x, hxj, hxi⟩⟩
    exact ⟨j, hj, hxij⟩
