import OMAStatements.S_arxiv_2111_08812
import Mathlib

open OMA.S_arxiv_2111_08812

lemma one_le_two_pow : ∀ m : ℕ, 1 ≤ 2 ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := one_le_two_pow m
    rw [pow_succ]
    omega

lemma int_trichotomy_nat (k : ℤ) :
    k < 0 ∨ k = ((0 : ℕ) : ℤ) ∨ ∃ j : ℕ, k = ((j + 1 : ℕ) : ℤ) := by
  cases k with
  | negSucc r =>
    left
    omega
  | ofNat r =>
    cases r with
    | zero =>
      right
      left
      rfl
    | succ j =>
      right
      right
      exact ⟨j, rfl⟩

lemma chooseInt_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) : chooseInt n k = 0 := by
  unfold chooseInt
  have h : ¬ (0 ≤ k) := by omega
  exact if_neg h

lemma chooseInt_natCast (n j : ℕ) : chooseInt n (j : ℤ) = n.choose j := by
  unfold chooseInt
  have h : 0 ≤ (j : ℤ) := by omega
  rw [if_pos h]
  rfl

lemma chooseInt_succ (m : ℕ) (k : ℤ) :
    chooseInt m k + chooseInt m (k - 1) = chooseInt (m + 1) k := by
  rcases int_trichotomy_nat k with hk | hk | ⟨j, hk⟩
  · rw [chooseInt_of_neg m hk,
        chooseInt_of_neg m (by omega : k - 1 < 0),
        chooseInt_of_neg (m + 1) hk]
  · rw [hk, chooseInt_natCast m 0, chooseInt_natCast (m + 1) 0,
        chooseInt_of_neg m (by omega : ((0 : ℕ) : ℤ) - 1 < 0)]
    simp
  · have hsub : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
    rw [hk, hsub, chooseInt_natCast m (j + 1), chooseInt_natCast m j,
        chooseInt_natCast (m + 1) (j + 1)]
    simp [Nat.choose_succ_succ] <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08812.main := by
  intro n l d
  simp only [predictedRank]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hsub : (d : ℤ) - 1 - 2 * (i : ℤ) = (d : ℤ) - 2 * (i : ℤ) - 1 := by ring
  have hm : (2 ^ (n + 1) - 1 : ℕ) + 1 = 2 ^ (n + 1) - 0 := by
    have hp : 1 ≤ 2 ^ (n + 1) := one_le_two_pow (n + 1)
    omega
  have hterm :
      chooseInt (2 ^ (n + 1) - 1) ((d : ℤ) - 2 * (i : ℤ)) +
        chooseInt (2 ^ (n + 1) - 1) ((d : ℤ) - 1 - 2 * (i : ℤ)) =
      chooseInt (2 ^ (n + 1) - 0) ((d : ℤ) - 2 * (i : ℤ)) := by
    rw [hsub, ← hm]
    exact chooseInt_succ (2 ^ (n + 1) - 1) ((d : ℤ) - 2 * (i : ℤ))
  rw [← Nat.add_mul, hterm]
