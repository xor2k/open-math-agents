import OMAStatements.S_mo_486070
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.Rat

theorem OMA.solution : type_of% @OMA.S_mo_486070.main := by
  intro H h
  apply top_unique
  intro q _
  have hn : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h
  simpa only [nsmul_eq_mul, mul_div_cancel₀ _ hn] using H.nsmul_index_mem (q / H.index)
