import OMAStatements.S_mo_444926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have hnq : n = q := by
    by_contra hne
    have hnq_sq : (n : ℝ) ^ 2 - (q : ℝ) ^ 2 ≠ 0 := by
      intro h0
      have hsq : (n : ℝ) ^ 2 = (q : ℝ) ^ 2 := sub_eq_zero.mp h0
      have hnp : (n : ℝ) = (q : ℝ) := by nlinarith
      exact hne (Nat.cast_injective hnp)
    have halpha : alpha = (((p : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((n : ℚ) ^ 2 - (q : ℚ) ^ 2) : ℚ) := by
      push_cast
      field_simp [hnq_sq]
      linarith
    exact ha ⟨((p : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((n : ℚ) ^ 2 - (q : ℚ) ^ 2), halpha.symm⟩
  refine ⟨?_, hnq⟩
  subst hnq
  have hmp : (m : ℝ) ^ 2 = (p : ℝ) ^ 2 := by linarith
  have hmp' : (m : ℝ) = (p : ℝ) := by nlinarith
  exact Nat.cast_injective hmp'
