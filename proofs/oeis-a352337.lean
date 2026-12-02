import OMAStatements.S_oeis_a352337

open OMA.S_oeis_a352337

theorem OMA.solution : type_of% @OMA.S_oeis_a352337.main := by
  classical
  intro hPowers m hm hTerm
  obtain ⟨j, _, hj⟩ := hTerm
  have hReach : ∃ n : ℕ, step^[n] m = 1 := ⟨j - 1, hj⟩
  have hFirst := Nat.find_spec hReach
  cases hIndex : Nat.find hReach with
  | zero =>
      rw [hIndex, Function.iterate_zero_apply] at hFirst
      exact (hm.ne' hFirst).elim
  | succ k =>
      have hBefore : step^[k] m ≠ 1 :=
        Nat.find_min hReach (by rw [hIndex]; exact Nat.lt_succ_self k)
      rw [hIndex, Function.iterate_succ_apply'] at hFirst
      have hPositive : 0 < step^[k] m := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h] at hFirst
        simp [step] at hFirst
      obtain ⟨r, hr⟩ := hPowers _ hPositive hFirst
      have hrPositive : 0 < r := by
        by_contra! h
        exact hBefore (by simpa [Nat.eq_zero_of_le_zero h] using hr)
      exact ⟨k + 1, r, Nat.succ_le_succ (Nat.zero_le k), hrPositive, by simpa [A] using hr⟩
