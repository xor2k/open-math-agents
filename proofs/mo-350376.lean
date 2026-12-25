import OMAStatements.S_mo_350376
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350376.main := by
  intro x y p q r s hy
  have key : ((p : ℝ) * s - r * q) ^ 2
      ≤ (((p + q * x) ^ 2 + (q * y) ^ 2) / y) * (((r + s * x) ^ 2 + (s * y) ^ 2) / y) := by
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hy hy)]
    nlinarith [sq_nonneg (((p : ℝ) + q * x) * (r + s * x) + (q * y) * (s * y))]
  refine ⟨key, fun h => le_trans ?_ key⟩
  have h1 : (1 : ℤ) ≤ (p * s - r * q) ^ 2 := by
    have := sq_pos_of_ne_zero h
    omega
  exact_mod_cast h1
