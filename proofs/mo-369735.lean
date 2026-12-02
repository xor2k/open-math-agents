import OMAStatements.S_mo_369735

open OMA.S_mo_369735

private theorem oddSum_eq_sq (k : ℕ) : oddSum k = k ^ 2 := by
  induction k with
  | zero => simp [oddSum]
  | succ k ih =>
    rw [oddSum, Finset.sum_range_succ, ← oddSum, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_369735.main := by
  constructor
  · intro n
    rw [alg, Nat.findGreatest_eq_iff]
    refine ⟨Nat.sqrt_le_self n, fun _ => ?_, fun k hk _ => ?_⟩
    · rw [oddSum_eq_sq]
      exact Nat.sqrt_le' n
    · rw [oddSum_eq_sq]
      exact not_le_of_gt (Nat.sqrt_lt'.mp hk)
  · intro n d
    have hscale : Real.sqrt ((100 : ℝ) ^ d) = (10 : ℝ) ^ d := by
      rw [← show (10 : ℝ) ^ 2 = 100 by norm_num, pow_right_comm,
        Real.sqrt_sq (by positivity)]
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Real.sqrt_mul (Nat.cast_nonneg n), hscale]
