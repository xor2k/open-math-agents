import OMAStatements.S_arxiv_2012_02617
import Mathlib

open OMA.S_arxiv_2012_02617

lemma conjugate_eq_zero_of_le {m n b : ℕ} {r : Fin m → ℕ} (hr : ∀ i, r i ≤ b)
    {j : Fin n} (hj : b ≤ j.val) :
    conjugate r j = 0 := by
  simp only [conjugate, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_lt]
  intro i
  exact le_trans (hr i) hj

lemma prefixSum_le_sum {n : ℕ} (c : Fin n → ℕ) (k : ℕ) :
    prefixSum c k ≤ ∑ j : Fin n, c j := by
  unfold prefixSum
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

lemma prefixSum_conjugate_eq_sum {m n b : ℕ} {r : Fin m → ℕ} (hr : ∀ i, r i ≤ b)
    {k : ℕ} (hk : b ≤ k) :
    prefixSum (conjugate (n := n) r) k = ∑ j : Fin n, conjugate r j := by
  unfold prefixSum
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
  exact conjugate_eq_zero_of_le hr (le_trans hk hj)

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617.main := by
  intro m n b r c _ _ _ hrb _ hsum
  constructor
  · intro h k hk _
    exact h k hk
  · intro h k hk
    by_cases hkb : k ≤ b
    · exact h k hk hkb
    · have hbk : b ≤ k := le_of_not_ge hkb
      calc
        prefixSum c k ≤ ∑ j : Fin n, c j := prefixSum_le_sum c k
        _ = ∑ j : Fin n, conjugate r j := hsum
        _ = prefixSum (conjugate (n := n) r) k := (prefixSum_conjugate_eq_sum hrb hbk).symm
