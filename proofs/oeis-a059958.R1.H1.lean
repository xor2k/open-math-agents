import OMAReductions.R_oeis_a059958_R1
import Mathlib

/-! Finite verification for `1 ≤ n ≤ 7`: the least `m ≥ 1` with `ω(m(m+1)) ≥ n` and the least
`b ≥ 2` with `ω(b) + ω(b-1) = n` are checked by exhaustive search below `715`. -/

open OMA.S_oeis_a059958

lemma sInf_eq_of {S : Set ℕ} {v : ℕ} (hv : v ∈ S) (h : ∀ m < v, m ∉ S) : sInf S = v :=
  le_antisymm (Nat.sInf_le hv) (by
    by_contra hc
    exact h _ (not_le.mp hc) (Nat.sInf_mem ⟨v, hv⟩))


lemma a_eq (n v : ℕ) (hv : 1 ≤ v ∧ n ≤ (v * (v + 1)).primeFactors.card)
    (h : ∀ m < v, ¬ (1 ≤ m ∧ n ≤ (m * (m + 1)).primeFactors.card)) : a n = v :=
  sInf_eq_of hv h

lemma base_eq (n v : ℕ) (hv : 2 ≤ v ∧ v.primeFactors.card + (v - 1).primeFactors.card = n)
    (h : ∀ m < v, ¬ (2 ≤ m ∧ m.primeFactors.card + (m - 1).primeFactors.card = n)) : base n = v :=
  sInf_eq_of hv h

theorem OMA.solution : OMA.R_oeis_a059958_R1.H1 := by
  unfold OMA.R_oeis_a059958_R1.H1
  intro n hn h7
  interval_cases n
  · rw [a_eq 1 1 (by decide +kernel) (by decide +kernel), base_eq 1 2 (by decide +kernel) (by decide +kernel)]
  · rw [a_eq 2 2 (by decide +kernel) (by decide +kernel), base_eq 2 3 (by decide +kernel) (by decide +kernel)]
  · rw [a_eq 3 5 (by decide +kernel) (by decide +kernel), base_eq 3 6 (by decide +kernel) (by decide +kernel)]
  · rw [a_eq 4 14 (by decide +kernel) (by decide +kernel), base_eq 4 15 (by decide +kernel) (by decide +kernel)]
  · rw [a_eq 5 65 (by decide +kernel) (by decide +kernel), base_eq 5 66 (by decide +kernel) (by decide +kernel)]
  · rw [a_eq 6 209 (by decide +kernel) (by decide +kernel), base_eq 6 210 (by decide +kernel) (by decide +kernel)]
  · rw [a_eq 7 714 (by decide +kernel) (by decide +kernel), base_eq 7 715 (by decide +kernel) (by decide +kernel)]
