import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H2_R2
import Mathlib

/-! Every positive integer is a power of 2 times an odd number (its 2-free part). -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H2_R2.H1 := by
  intro n hn
  have h2 : (2:ℕ).Prime := Nat.prime_two
  have hv : padicValNat 2 n = n.factorization 2 := by
    rw [Nat.factorization_def n h2]
  rw [hv]
  refine ⟨(Nat.ordProj_mul_ordCompl_eq_self n 2).symm, ?_⟩
  have hc := Nat.coprime_ordCompl h2 hn.ne'
  exact (Nat.coprime_two_left).mp hc
