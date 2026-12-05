import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R1.H1 := by
  intro p m hp
  have hprod :
      m.centralBinom * m.factorial * m.factorial = (2 * m).factorial := by
    simpa only [Nat.centralBinom, two_mul] using
      Nat.add_choose_mul_factorial_mul_factorial m m
  have hc := Nat.centralBinom_ne_zero m
  have hf := Nat.factorial_ne_zero m
  have hfac :
      m.centralBinom.factorization p + m.factorial.factorization p +
        m.factorial.factorization p = (2 * m).factorial.factorization p := by
    simpa only [Nat.factorization_mul (mul_ne_zero hc hf) hf,
      Nat.factorization_mul hc hf, Finsupp.add_apply] using
      congrArg (fun n : ℕ => n.factorization p) hprod
  have hscaled := congrArg (fun k : ℕ => (p - 1) * k) hfac
  simp only [Nat.mul_add] at hscaled
  have hLegendre (n : ℕ) :
      (p - 1) * n.factorial.factorization p + (p.digits n).sum = n := by
    rw [Nat.sub_one_mul_factorization_factorial hp,
      Nat.sub_add_cancel (Nat.digit_sum_le p n)]
  have hm := hLegendre m
  have hdouble := hLegendre (2 * m)
  omega
