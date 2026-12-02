import OMAStatements.S_mo_192201

/-!
The Gregory–Newton formula expands the values of a polynomial in binomial coefficients.
Summing on this basis uses the hockey-stick identity, as in Ira Gessel's argument
at https://mathoverflow.net/questions/208172/closed-form-for-binomial-coefficient-sum/376645.
-/

namespace NewtonAverage

open Finset Function OMA.S_mo_192201 Polynomial

private theorem binomPoly_eval_nat (m n : ℕ) :
    (binomPoly n).eval (m : ℚ) = (m.choose n : ℚ) := by
  rw [binomPoly, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div,
    descPochhammer_eval_eq_prod_range, eval_prod, div_eq_mul_inv, mul_comm]
  simp only [eval_sub, eval_X, eval_C]

private theorem newtonCoeff_eq_forwardDiff (f : Polynomial ℚ) (n : ℕ) :
    newtonCoeff f n = (fwdDiff (1 : ℚ))^[n] f.eval 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [newtonCoeff, zero_add, nsmul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]

private theorem newtonCoeff_eq_zero_of_natDegree_lt {f : Polynomial ℚ} {n : ℕ}
    (hn : f.natDegree < n) : newtonCoeff f n = 0 := by
  rw [newtonCoeff_eq_forwardDiff, fwdDiff_iter_eq_zero_of_degree_lt hn]
  rfl

private theorem eval_eq_newton (f : Polynomial ℚ) (k : ℕ) :
    f.eval (k : ℚ) = ∑ n ∈ range (f.natDegree + 1), newtonCoeff f n * (k.choose n : ℚ) := by
  calc
    f.eval (k : ℚ) = ∑ n ∈ range (k + 1), newtonCoeff f n * (k.choose n : ℚ) := by
      simpa only [zero_add, nsmul_eq_mul', one_mul, ← newtonCoeff_eq_forwardDiff]
        using shift_eq_sum_fwdDiff_iter (1 : ℚ) f.eval k (0 : ℚ)
    _ = _ := by
      rcases le_total k f.natDegree with hk | hk
      · apply sum_subset (range_mono (Nat.succ_le_succ hk))
        intro n _ hn
        have hkn : k < n := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hn
        rw [Nat.choose_eq_zero_of_lt hkn, Nat.cast_zero, mul_zero]
      · symm
        apply sum_subset (range_mono (Nat.succ_le_succ hk))
        intro n _ hn
        have hfn : f.natDegree < n := by
          simpa only [mem_range, not_lt, Nat.succ_le_iff] using hn
        rw [newtonCoeff_eq_zero_of_natDegree_lt hfn, zero_mul]

private theorem sum_choose (m n : ℕ) :
    (∑ k ∈ range m, (k.choose n : ℚ)) = (m.choose (n + 1) : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, add_comm]

private theorem average_choose (m n : ℕ) :
    (1 / ((m + 1 : ℕ) : ℚ)) * (∑ k ∈ range (m + 1), (k.choose n : ℚ)) =
      (m.choose n : ℚ) / ((n + 1 : ℕ) : ℚ) := by
  rw [sum_choose, one_div, inv_mul_eq_div]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  rw [mul_comm (m.choose n : ℚ)]
  exact_mod_cast (Nat.add_one_mul_choose_eq m n).symm

end NewtonAverage

open Finset NewtonAverage OMA.S_mo_192201 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_192201.main := by
  intro f m
  simp only [newtonDivide, eval_finsetSum, eval_mul, eval_C, binomPoly_eval_nat]
  simp_rw [eval_eq_newton f]
  rw [Finset.sum_comm, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_sum, mul_left_comm, average_choose]
  ring
