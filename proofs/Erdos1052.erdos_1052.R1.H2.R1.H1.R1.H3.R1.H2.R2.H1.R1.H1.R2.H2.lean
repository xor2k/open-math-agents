import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R2.H2 := by
  intro hnot
  exfalso
  apply hnot
  intro k
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp⟩
