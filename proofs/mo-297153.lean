import OMAStatements.S_mo_297153

open OMA.S_mo_297153

theorem OMA.solution : type_of% @OMA.S_mo_297153.main := by
  intro β n
  have shift (i : ℕ) :
      β ^ ((2 : ℕ) ^ (i + 1)) = (β ^ 2) ^ ((2 : ℕ) ^ i) := by
    calc
      β ^ ((2 : ℕ) ^ (i + 1)) = β ^ (2 * (2 : ℕ) ^ i) := by
        rw [pow_succ (2 : ℕ) i, Nat.mul_comm ((2 : ℕ) ^ i) 2]
      _ = (β ^ 2) ^ ((2 : ℕ) ^ i) := pow_mul β 2 (2 ^ i)
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_one, shift, add_comm]
