import OMAStatements.S_mo_281249

open scoped NNReal

/-- The finite truncations realize the obstruction from infinite trace values
pointed out by Matthew Daws on MathOverflow (question 281249). -/
theorem OMA.solution : type_of% @OMA.S_mo_281249.main := by
  rintro ⟨E, hAdd, _, hExt⟩
  let a : ℕ → ℝ≥0 := fun n => 2 ^ (n + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (E a 0)
  let cut : ℕ → ℝ≥0 := fun n => if n < N then a n else 0
  let tail : ℕ → ℝ≥0 := fun n => if n < N then 0 else a n
  have hBound : ∃ C : ℝ≥0, ∀ n, cut n ≤ C := by
    refine ⟨2 ^ (N + 1), fun n => ?_⟩
    by_cases hn : n < N
    · simpa only [cut, if_pos hn, a] using
        (pow_le_pow_right₀ (show (1 : ℝ≥0) ≤ 2 by norm_num)
          (Nat.succ_le_succ (Nat.le_of_lt hn)))
    · simp [cut, hn]
  have hTrace : S_mo_281249.trace cut = (N : ℝ≥0) := by
    unfold S_mo_281249.trace
    rw [tsum_eq_sum (s := Finset.range N)]
    · calc
        ∑ n ∈ Finset.range N, (2 : ℝ≥0)⁻¹ ^ (n + 1) * cut n =
            ∑ _n ∈ Finset.range N, (1 : ℝ≥0) := by
          apply Finset.sum_congr rfl
          intro n hn
          simp only [cut, if_pos (Finset.mem_range.mp hn), a, ← mul_pow]
          rw [inv_mul_cancel₀ (by norm_num : (2 : ℝ≥0) ≠ 0), one_pow]
        _ = N := by simp
    · intro n hn
      simp [cut, Finset.mem_range.not.mp hn]
  have hSplit : cut + tail = a := by
    funext n
    by_cases hn : n < N <;> simp [cut, tail, hn]
  have hCut : E cut 0 = (N : ℝ≥0) :=
    (congrFun (hExt cut hBound) 0).trans hTrace
  have hDecompose : E cut 0 + E tail 0 = E a 0 :=
    (congrFun (hAdd cut tail) 0).symm.trans (congrArg (fun x => E x 0) hSplit)
  exact hN.not_ge (calc
    (N : ℝ≥0) = E cut 0 := hCut.symm
    _ ≤ E cut 0 + E tail 0 := le_self_add
    _ = E a 0 := hDecompose)
