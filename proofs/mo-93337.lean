import OMAStatements.S_mo_93337

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d hab hadd
  have hsum : (a * d - b * c) ^ 2 + (a * b + c * d) ^ 2 = 0 := by
    calc
      _ = (a * d + b * c) ^ 2 + (a * b - c * d) ^ 2 := by ring
      _ = 0 := by rw [hadd, sub_eq_zero.mpr hab]; norm_num
  -- adapted from `zero_sum_squares` in proofs/erdos-811.R1.H2.R1.H2.lean
  have hdet := ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum).1
  exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hdet
