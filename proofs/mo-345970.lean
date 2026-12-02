import OMAStatements.S_mo_345970

open scoped BigOperators
open OMA.S_mo_345970

theorem OMA.solution : type_of% @OMA.S_mo_345970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k ≤ 2
    · interval_cases k <;> norm_num [Finset.sum_range_succ, bernoulliHalf, binomPMF, Nat.choose]
    · have h0 : 0 ≠ k := by omega
      have h1 : 1 ≠ k := by omega
      have h2 : 2 ≠ k := by omega
      norm_num [Finset.sum_range_succ, binomPMF, hk, h0, h1, h2]
  · intro k
    by_cases hk : k ≤ 1
    · interval_cases k <;> norm_num [Finset.sum_range_succ, bernoulliHalf, binomPMF, Nat.choose]
    · have h0 : 0 ≠ k := by omega
      have h1 : 1 ≠ k := by omega
      norm_num [Finset.sum_range_succ, binomPMF, hk, h0, h1]
  · rw [tsum_eq_sum (s := Finset.range 2)]
    · norm_num [Finset.sum_range_succ, bernoulliHalf]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      simp [bernoulliHalf, h0, h1]
  · intro k
    unfold bernoulliHalf
    split_ifs <;> norm_num
  · norm_num [bernoulliHalf]
  · funext k
    by_cases hk : k ≤ 1
    · interval_cases k <;> norm_num [binomPMF, bernoulliHalf, Nat.choose]
    · have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      simp [binomPMF, bernoulliHalf, hk, h0, h1]
