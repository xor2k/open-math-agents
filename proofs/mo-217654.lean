import OMAStatements.S_mo_217654

theorem OMA.solution : type_of% @OMA.S_mo_217654.main := by
  intro n _ N k
  have hN : N = 2 ^ n * 4 := by
    norm_num [N, pow_add]
  have hbinaryPower : 0 < 2 ^ n := by positivity
  have hk : 0 < k := Nat.log_pos (by decide) (by omega : 3 ≤ N - 1)
  have hpow : 3 ^ k ≤ N - 1 := Nat.pow_log_le_self 3 (by omega)
  have hnext : N - 1 < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (N - 1)
  have hupper : N ≤ 3 ^ k * 3 := by
    rw [pow_succ] at hnext
    omega
  refine ⟨hk, by omega, Finset.card_eq_zero.mpr ?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpRange, _, hlow, hhigh, hternary⟩ := Finset.mem_filter.mp hp
  have hpN := Finset.mem_range.mp hpRange
  have hquot : p / 2 ^ n < 4 := (Nat.div_lt_iff_lt_mul hbinaryPower).mpr (by omega)
  change p / 2 ^ n % 2 = 0 at hlow
  change p / 2 ^ (n + 1) % 2 = 0 at hhigh
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at hhigh
  have hpBinary : p < 2 ^ n := by
    have hzero : p / 2 ^ n = 0 := by
      generalize p / 2 ^ n = q at hquot hlow hhigh ⊢
      omega
    exact (Nat.div_eq_zero_iff.mp hzero).resolve_left hbinaryPower.ne'
  have hpTernary : p < 3 ^ k := by omega
  simp [S_mo_217654.digit, Nat.div_eq_of_lt hpTernary] at hternary
