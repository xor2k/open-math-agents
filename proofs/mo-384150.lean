import OMAStatements.S_mo_384150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384150.main := by
  intro f x x₀ n hx hf hf'
  exact taylor_mean_remainder_lagrange hx hf hf'
