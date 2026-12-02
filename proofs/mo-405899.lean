import OMAStatements.S_mo_405899
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405899.main := by
  have h : (3:ℂ) + 1 = ((3:ℕ):ℂ) + 1 := by norm_num
  have h1 : (1:ℂ) = ((0:ℕ):ℂ) + 1 := by norm_num
  rw [h, Complex.Gamma_nat_eq_factorial]
  rw [h1, Complex.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]
