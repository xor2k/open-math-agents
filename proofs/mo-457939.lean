import OMAStatements.S_mo_457939

theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step neg pos N
  obtain ⟨i, hiN, hfi⟩ := neg N
  obtain ⟨j, hij, hfj⟩ := pos i
  have hex : ∃ k, i ≤ k ∧ 0 ≤ f k := ⟨j, hij, le_of_lt hfj⟩
  classical
  let k := Nat.find hex
  have hk : i ≤ k ∧ 0 ≤ f k := Nat.find_spec hex
  have hki : i < k := by
    refine lt_of_le_of_ne hk.1 ?_
    intro h_eq
    rw [← h_eq] at hk
    omega
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one] at hm_eq
  have hm_lt : f m < 0 := by
    by_contra! hm
    have := Nat.find_min hex (by omega : m < k)
    exact this ⟨by omega, hm⟩
  have hstep := step m
  rw [hm_eq] at hk
  refine ⟨m + 1, by omega, by omega⟩
