import OMAStatements.S_mo_421938
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht
  dsimp only
  constructor
  · simp [sub_self, zero_div]
  · refine div_pos ?_ (Real.sqrt_pos.mpr (by positivity))
    rw [sub_pos, Real.exp_lt_exp]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    nlinarith [mul_pos hx hy]
