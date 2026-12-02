import OMAStatements.S_mo_427816
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427816.main := by
  intro K _ _ p
  refine ⟨∑ i ∈ p.support, Polynomial.C (p.coeff i / (i+1)) * Polynomial.X ^ (i+1), ?_⟩
  simp only [Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ((i:K)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have : p.coeff i / ((i:K)+1) * ((i+1 : ℕ) : K) = p.coeff i := by
    push_cast; field_simp
  rw [this]; simp
