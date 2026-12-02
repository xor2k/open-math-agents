import OMAStatements.S_oeis_a347840

open OMA.S_oeis_a347840

/-- The recursion replaces the current positive index by a smaller positive index
    whenever the corresponding odd number is divided by four. -/
private theorem aAux_lt (k n : ℕ) (hn : 1 ≤ n) : aAux k n < 2 * n := by
  induction k generalizing n with
  | zero =>
      change 1 < 2 * n
      omega
  | succ k ih =>
      rw [aAux]
      split
      · rename_i hmod
        have hpos : 1 ≤ (n + 1) / 4 := by omega
        have hle : (n + 1) / 4 ≤ n := by omega
        exact (ih _ hpos).trans_le (Nat.mul_le_mul_left 2 hle)
      · omega

theorem OMA.solution : type_of% @OMA.S_oeis_a347840.main := by
  intro n hn
  exact aAux_lt n n hn
