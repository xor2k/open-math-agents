import OMAStatements.S_mo_181963

-- adapted from `zd_shift` in proofs/oeis-a214980.lean
private theorem zeckendorf_cons_of_bounds {n k : ℕ} (hn : 0 < n)
    (hlo : Nat.fib k ≤ n) (hhi : n < Nat.fib (k + 1)) :
    n.zeckendorf = k :: (n - Nat.fib k).zeckendorf := by
  have h₁ := Nat.le_greatestFib.mpr hlo
  have h₂ := Nat.greatestFib_lt.mpr hhi
  have hk : n.greatestFib = k := by omega
  rw [Nat.zeckendorf_of_pos hn, hk]

theorem OMA.solution : type_of% @OMA.S_mo_181963.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.zeckendorf_zero, List.map_nil, List.sum_nil]
    · have hlo := Nat.fib_greatestFib_le n
      have hhi := Nat.lt_fib_greatestFib_add_one n
      have hp := Nat.fib_pos.mpr (Nat.greatestFib_pos.mpr hn)
      have hrem := Nat.sub_lt hn hp
      rw [zeckendorf_cons_of_bounds hn hlo hhi, List.map_cons, List.sum_cons, ih _ hrem]
      omega
