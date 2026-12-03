import OMAStatements.S_mo_58182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M h
  have h' : Complex.exp c - 1 ≠ 0 := sub_ne_zero.2 h
  rw [eq_div_iff h']
  have : ∀ k : ℕ, Complex.exp ((k : ℂ) * c) = (Complex.exp c) ^ k := fun k => by
    rw [← Complex.exp_nat_mul]
  simp_rw [this]
  generalize Complex.exp c = x
  induction M with
  | zero => simp [Finset.sum_Ico_succ_top]; ring
  | succ m ih =>
    rw [show N + (m+1) + 1 = (N + m + 1) + 1 by ring, Finset.sum_Ico_succ_top (by omega), add_mul, ih]
    ring
