import OMAStatements.S_mo_378802

open Finset
open scoped BigOperators

/-- Pascal's identity writes each signed coefficient as a successive difference. -/
private theorem alternating_choose_tail (n j : ℕ) (hj : j ≤ n + 1) :
    (∑ k ∈ Ico j (n + 1), (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ)) =
      (-1 : ℂ) ^ j * (n.choose j : ℂ) := by
  let a (k : ℕ) : ℂ := (-1 : ℂ) ^ k * (n.choose k : ℂ)
  have hdiff (k : ℕ) :
      (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) = a k - a (k + 1) := by
    dsimp [a]
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  have hend : a (n + 1) = 0 := by
    simp [a, Nat.choose_succ_self]
  simp_rw [hdiff]
  simpa only [neg_sub_neg, hend, sub_zero] using
    Finset.sum_Ico_sub (fun k => -a k) hj

theorem OMA.solution : type_of% @OMA.S_mo_378802.main := by
  intro θ z n
  let f (k : ℕ) : ℂ := θ (k + 1) / ((k : ℂ) + 1) ^ z
  change (∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * f k) =
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) *
      ∑ j ∈ range (k + 1), f j
  symm
  calc
    _ = ∑ j ∈ range (n + 1), ∑ k ∈ Ico j (n + 1),
          (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) * f j := by
      simp_rw [mul_sum]
      simpa only [Nat.Ico_zero_eq_range] using
        (sum_Ico_Ico_comm 0 (n + 1)
          (fun j k => (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) * f j)).symm
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_mul, alternating_choose_tail n j (mem_range.mp hj).le]
