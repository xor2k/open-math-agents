import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H3_R2.H3 := by
  intro a ha
  have hev : Even (2 ^ a) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have hodd : Odd (2 ^ a + 1) := hev.add_one
  refine ⟨?_, hodd⟩
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have h2 : 2 ∣ 2 ^ a + 1 := by rwa [add_comm]
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
