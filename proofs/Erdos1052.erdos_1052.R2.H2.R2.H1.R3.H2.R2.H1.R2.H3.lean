import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H1_R2
import Mathlib

/-! For `a ≥ 1`, `2 ^ a` is even, so `2 ^ a + 1` is odd and has 2-adic valuation `0`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H1_R2.H3 := by
  intro a ha
  have he : Even (2 ^ a) := (Nat.even_pow.2 ⟨even_two, by omega⟩)
  have ho : Odd (2 ^ a + 1) := he.add_one
  refine ⟨?_, ho⟩
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [add_comm]
  intro h
  exact (Nat.not_even_iff_odd.2 (add_comm (2 ^ a) 1 ▸ ho)) (even_iff_two_dvd.2 h)
