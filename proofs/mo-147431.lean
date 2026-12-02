import OMAStatements.S_mo_147431

theorem OMA.solution : type_of% @OMA.S_mo_147431.main := by
  intro Q hQ N
  obtain ⟨k, hk⟩ := hQ
  refine ⟨(k : ℚ), 1, Finset.Icc 1 (N + 1), ?_, ?_⟩
  · simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Nat.lt_succ_self N
  · intro n hn
    exact ⟨(Finset.mem_Icc.mp hn).1, k, hk, by simp⟩
