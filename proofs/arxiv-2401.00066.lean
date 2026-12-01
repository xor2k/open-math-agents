import OMAStatements.S_arxiv_2401_00066

open Finset

private theorem ascFactorial_stirling (e b : ℕ) :
    e.ascFactorial b = ∑ k ∈ range (b + 1), e ^ k * Nat.stirlingFirst b k := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hzero : b * Nat.stirlingFirst b 0 = 0 := by cases b <;> simp
    have hshift :
        (∑ k ∈ range (b + 1), e ^ (k + 1) * (b * Nat.stirlingFirst b (k + 1))) =
          b * ∑ k ∈ range (b + 1), e ^ k * Nat.stirlingFirst b k := by
      conv_lhs => rw [sum_range_succ]
      conv_rhs => rw [sum_range_succ', mul_add]
      simp only [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self b), mul_zero,
        add_zero, pow_zero, one_mul, hzero, mul_sum]
      exact sum_congr rfl fun k _ => by ac_rfl
    rw [Nat.ascFactorial_succ, ih]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.stirlingFirst_succ_zero, mul_zero, add_zero, Nat.stirlingFirst_succ_succ,
      mul_add, sum_add_distrib, hshift]
    rw [add_comm e b, add_mul]
    simp only [pow_succ', mul_assoc, ← mul_sum]

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_00066.main := by
  intro b e hb he
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have hsum : e.ascFactorial (n + 1) =
      e * ∑ k ∈ range (n + 1), e ^ k * Nat.stirlingFirst (n + 1) (k + 1) := by
    rw [ascFactorial_stirling, sum_range_succ']
    simp only [Nat.stirlingFirst_succ_zero, mul_zero, add_zero, pow_succ', mul_assoc, ← mul_sum]
  have hsplit : e * (e + 1).ascFactorial n = e.ascFactorial (n + 1) := by
    rw [Nat.succ_ascFactorial, Nat.ascFactorial_succ]
  have htop : n.succ + e - 1 = e + n := by omega
  rw [Nat.succ_sub_one, htop, Nat.choose_symm_add (a := e) (b := n),
    ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact Nat.eq_of_mul_eq_mul_left he (hsplit.trans hsum)
