import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1.H1 := by
  unfold H1
  intro P r d hP hd horder
  letI : Fact P.Prime := ⟨hP⟩
  have hsquare : ((r : ZMod P) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm d 2, ← horder, pow_orderOf_eq_one]
  have hne : (r : ZMod P) ^ d ≠ 1 := by
    intro h
    have hdvd : 2 * d ∣ d := by
      rw [← horder]
      exact orderOf_dvd_of_pow_eq_one h
    have hle := Nat.le_of_dvd hd hdvd
    omega
  have hprod : ((r : ZMod P) ^ d - 1) * ((r : ZMod P) ^ d + 1) = 0 := by
    linear_combination hsquare
  have hadd : (r : ZMod P) ^ d + 1 = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact (hne (sub_eq_zero.mp h)).elim
    · exact h
  have hcast : ((r ^ d + 1 : ℕ) : ZMod P) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hadd
  simpa only [ZMod.natCast_eq_zero_iff] using hcast
