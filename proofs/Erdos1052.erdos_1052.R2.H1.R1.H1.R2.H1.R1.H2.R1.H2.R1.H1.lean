import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! An odd exponent of two has zero two-adic valuation. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n _ hCase _ _
  dsimp only
  intro _ _
  rw [Nat.factorization_eq_zero_of_not_dvd hCase.1.not_two_dvd_nat]
