import OMAStatements.S_mo_184377

open OMA.S_mo_184377

theorem OMA.solution : type_of% @OMA.S_mo_184377.main := by
  intro n A Z H P hzero hstep k
  induction k with
  | zero => exact hzero
  | succ k ih =>
    simpa only [ih, zero_mul, mul_zero, sub_zero, add_zero] using hstep k
