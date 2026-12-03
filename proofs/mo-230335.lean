import OMAStatements.S_mo_230335
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA hB hP hQ
  rw [Polynomial.coeff_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  simp only [abs_mul]
  refine le_trans (Finset.sum_le_sum fun x _ => mul_le_mul (hP x.1) (hQ x.2) (abs_nonneg _) hA) ?_
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_assoc]
