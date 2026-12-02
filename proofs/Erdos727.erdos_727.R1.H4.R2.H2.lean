import OMAReductions.R_Erdos727_erdos_727_R1_H4_R2
import Mathlib

/-! The valuation shift in the reduction of Erdős problem 727. -/

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1_H4_R2.H2 := by
  intro n i p hp hi hsmall hd
  induction i generalizing n with
  | zero => omega
  | succ i ih =>
    have htwo : ¬ p ∣ 2 := fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    have hodd : ¬ p ∣ 2 * n + 1 := by
      intro h
      have hdiff := Nat.dvd_sub (dvd_mul_of_dvd_right hd 2) h
      have heq : 2 * (n + (i + 1)) - (2 * n + 1) = 2 * i + 1 := by omega
      rw [heq] at hdiff
      have := Nat.le_of_dvd (by omega : 0 < 2 * i + 1) hdiff
      omega
    have hstep := congrArg (fun m : ℕ => m.factorization p)
      (Nat.succ_mul_centralBinom_succ n)
    simp only [Nat.factorization_mul (by omega : n + 1 ≠ 0)
        (Nat.centralBinom_pos (n + 1)).ne',
      Nat.factorization_mul (by omega : 2 * n + 1 ≠ 0)
        (Nat.centralBinom_pos n).ne',
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0)
        (mul_ne_zero (by omega : 2 * n + 1 ≠ 0) (Nat.centralBinom_pos n).ne'),
      mul_assoc, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd htwo,
      Nat.factorization_eq_zero_of_not_dvd hodd, zero_add] at hstep
    by_cases hz : i = 0
    · simpa [hz] using hstep.symm
    · have hfirst : ¬ p ∣ n + 1 := by
        intro h
        have hdiff := Nat.dvd_sub hd h
        have heq : n + (i + 1) - (n + 1) = i := by omega
        rw [heq] at hdiff
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdiff
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hfirst, zero_add] at hstep
      have hindex : n + 1 + i = n + (i + 1) := by omega
      rw [← hstep, ← hindex]
      exact ih (n + 1) (Nat.pos_of_ne_zero hz) (by omega) (hindex ▸ hd)
