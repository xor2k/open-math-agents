import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2_H2_R1.H1 := by
  unfold H1
  intro X m _hX hm
  let g := X.gcd (m.primeFactors.gcd (fun p => m.factorization p))
  change ∃ y : ℕ, 2 ≤ y ∧ m = y ^ g
  have hg (p : ℕ) (hp : p ∈ m.primeFactors) : g ∣ m.factorization p :=
    dvd_trans (Nat.gcd_dvd_right X _)
      (Finset.gcd_dvd (f := fun q => m.factorization q) hp)
  let y := m.primeFactors.prod (fun p => p ^ (m.factorization p / g))
  have hm0 : m ≠ 0 := by omega
  have heq : m = y ^ g := by
    calc
      m = m.primeFactors.prod (fun p => p ^ m.factorization p) := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hm0).symm
      _ = y ^ g := by
        change _ = (m.primeFactors.prod (fun p => p ^ (m.factorization p / g))) ^ g
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl ?_
        intro p hp
        rw [← pow_mul, Nat.div_mul_cancel (hg p hp)]
  refine ⟨y, ?_, heq⟩
  by_contra hy
  have hy1 : y ≤ 1 := by omega
  have hm1 : m ≤ 1 := by
    rw [heq]
    simpa only [one_pow] using Nat.pow_le_pow_left hy1 g
  omega
