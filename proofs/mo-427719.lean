import OMAStatements.S_mo_427719

open Finset Polynomial OMA.S_mo_427719

private theorem entry_eq_zero_of_le (a : ℕ → ℂ) (j n : ℕ) (h : n ≤ j) :
    entry a j n = 0 := by
  induction j generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    simp [entry, hn]
  | succ j ih =>
    rw [entry]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn := Finset.mem_range.mp hk
    rw [ih k (by omega), mul_zero]

private theorem binomial_zero : binomialPolynomial 0 = 1 := by
  simp [binomialPolynomial]

private theorem binomial_eval_succ (j : ℕ) (x : ℂ) :
    (binomialPolynomial (j + 1)).eval (x + 1) =
      (binomialPolynomial (j + 1)).eval x + (binomialPolynomial j).eval x := by
  have shift : (descPochhammer ℂ (j + 1)).eval (x + 1) =
      (x + 1) * (descPochhammer ℂ j).eval x := by
    rw [descPochhammer_succ_left]
    simp [eval_comp]
  simp only [binomialPolynomial, eval_mul, eval_C, descPochhammer_map]
  rw [shift, descPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hj : (j : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero j)
  have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_427719.main := by
  intro a _
  let P (n : ℕ) : Polynomial ℂ :=
    ∑ j ∈ range n, C (entry a j n) * binomialPolynomial j
  have hEval (n : ℕ) (x : ℂ) :
      (P n).eval x = ∑ j ∈ range n, entry a j n * (binomialPolynomial j).eval x := by
    simp [P, eval_finsetSum, eval_mul]
  refine ⟨P, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · simp [P, entry, binomial_zero]
  · intro n hn
    rw [hEval]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = 0
    · subst j
      simp [entry, show n ≠ 1 by omega]
    · simp [binomialPolynomial, hj]
  · intro n
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have hjn := Finset.mem_range.mp hj
    calc
      _ ≤ (binomialPolynomial j).natDegree := natDegree_C_mul_le _ _
      _ ≤ j := by
        simpa [binomialPolynomial] using
          (natDegree_C_mul_le ((j.factorial : ℂ)⁻¹) (descPochhammer ℂ j))
      _ ≤ n - 1 := by omega
  · intro n hn x
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hShift : (P (m + 1)).eval (x + 1) = (P (m + 1)).eval x +
        ∑ j ∈ range m, entry a (j + 1) (m + 1) * (binomialPolynomial j).eval x := by
      rw [hEval, hEval, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [binomial_zero, eval_one, mul_one, binomial_eval_succ, mul_add, sum_add_distrib]
      ring
    rw [hShift]
    congr 1
    calc
      _ = ∑ j ∈ range (m + 1), entry a (j + 1) (m + 1) * (binomialPolynomial j).eval x := by
        rw [Finset.sum_range_succ, entry_eq_zero_of_le a (m + 1) (m + 1) le_rfl,
          zero_mul, add_zero]
      _ = ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1),
          bell a (m + 1) k * (entry a j k * (binomialPolynomial j).eval x) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [entry, sum_mul]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← mul_sum, hEval]
        congr 1
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.le_of_lt (Finset.mem_range.mp hk)))
          fun j _ hj => ?_
        have hkj : k ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
        rw [entry_eq_zero_of_le a j k hkj, zero_mul]
