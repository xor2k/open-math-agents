import OMAReductions.R_oeis_a010048_R2
import Mathlib

namespace OMA.R_oeis_a010048_R2

open OMA.S_oeis_a010048 Polynomial Finset

private def fibFact (n : ℕ) : ℕ :=
  ∏ i ∈ range n, Nat.fib (i + 1)

private theorem fibFact_pos (n : ℕ) : 0 < fibFact n :=
  Finset.prod_pos fun i _ => Nat.fib_pos.mpr (Nat.succ_pos i)

private theorem fibFact_split {n k : ℕ} (hk : k ≤ n) :
    fibFact n = fibFact (n - k) * ∏ i ∈ range k, Nat.fib (n - i) := by
  calc
    fibFact n = fibFact (n - k) * ∏ i ∈ range k, Nat.fib (n - k + i + 1) := by
      simpa only [fibFact, Nat.sub_add_cancel hk] using
        (Finset.prod_range_add (fun i => Nat.fib (i + 1)) (n - k) k)
    _ = _ := by
      congr 1
      rw [← Finset.prod_range_reflect (fun i => Nat.fib (n - k + i + 1)) k]
      refine Finset.prod_congr rfl fun i hi => congrArg Nat.fib ?_
      have hi_lt := Finset.mem_range.mp hi
      omega

private theorem fibonomial_eq_factorial_quotient {n k : ℕ} (hk : k ≤ n) :
    fibonomial n k = fibFact n / (fibFact k * fibFact (n - k)) := by
  change (∏ i ∈ range k, Nat.fib (n - i)) / fibFact k = _
  rw [fibFact_split hk, mul_comm (fibFact k) (fibFact (n - k)),
    Nat.mul_div_mul_left _ _ (fibFact_pos _)]

private theorem fibonomial_symm {n k : ℕ} (hk : k ≤ n) :
    fibonomial n (n - k) = fibonomial n k := by
  rw [fibonomial_eq_factorial_quotient (Nat.sub_le n k),
    fibonomial_eq_factorial_quotient hk, Nat.sub_sub_self hk,
    mul_comm (fibFact (n - k)) (fibFact k)]

private theorem coeff_fibPoly_self (n : ℕ) : (fibPoly n).coeff n = 1 := by
  have hzero : fibonomial n 0 = 1 := by simp [fibonomial]
  have htop : fibonomial n n = 1 := by
    simpa only [Nat.sub_zero, hzero] using fibonomial_symm (Nat.zero_le n)
  simp [fibPoly, finsetSum_coeff, htop]

private theorem isRoot_neg_one_of_odd {n : ℕ} (hn : Odd n) : (fibPoly n).IsRoot (-1) := by
  rw [Polynomial.IsRoot, fibPoly]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  let term (k : ℕ) : ℚ := (fibonomial n k : ℚ) * (-1) ^ k
  change (∑ k ∈ range (n + 1), term k) = 0
  have hreflect : (∑ k ∈ range (n + 1), term (n - k)) = ∑ k ∈ range (n + 1), term k := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect term (n + 1)
  have hneg : (∑ k ∈ range (n + 1), term (n - k)) = -(∑ k ∈ range (n + 1), term k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hsign : (-1 : ℚ) ^ (n - k) = -((-1 : ℚ) ^ k) := by
      calc
        (-1 : ℚ) ^ (n - k) = (-1 : ℚ) ^ (n - k) * (-1) ^ k * (-1) ^ k := by
          rw [mul_assoc, ← mul_pow]
          norm_num
        _ = -((-1 : ℚ) ^ k) := by
          rw [← pow_add, Nat.sub_add_cancel hkn, hn.neg_one_pow, neg_one_mul]
    simp only [term, fibonomial_symm hkn, hsign, mul_neg]
  exact eq_zero_of_neg_eq (hreflect.symm.trans hneg).symm

end OMA.R_oeis_a010048_R2

open OMA.R_oeis_a010048_R2 OMA.S_oeis_a010048 Polynomial in
theorem OMA.solution : OMA.R_oeis_a010048_R2.H1 := by
  intro n hn hgt hirr
  have hdeg : n ≤ (fibPoly n).natDegree :=
    le_natDegree_of_ne_zero (by simp [coeff_fibPoly_self])
  exact hirr.not_isRoot_of_natDegree_ne_one (by omega) (isRoot_neg_one_of_odd hn)
