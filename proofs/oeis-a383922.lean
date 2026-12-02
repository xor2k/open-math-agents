import OMAStatements.S_oeis_a383922
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a383922.main := by
  simp only [OMA.S_oeis_a383922.a, OMA.S_oeis_a383922.A002104, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num
