import OMAStatements.S_mo_429871

open OMA.S_mo_429871 (IsAliveNext liveNeighbours)

theorem OMA.solution : type_of% @OMA.S_mo_429871.main := by
  intro C hC x hAlive
  have hNeighbours : liveNeighbours C x ≤ C.card := Finset.card_filter_le C _
  unfold IsAliveNext at hAlive
  rcases hAlive with ⟨hx, hTwo | hThree⟩ | ⟨_, hThree⟩
  · have hStrict : liveNeighbours C x < C.card := by
      unfold liveNeighbours
      exact Finset.card_lt_card <|
        (Finset.ssubset_iff_of_subset (Finset.filter_subset _ C)).2 ⟨x, hx, by simp⟩
    omega
  · omega
  · omega
