import OMAStatements.S_arxiv_1810_03699
import Mathlib

namespace H
open OMA.S_arxiv_1810_03699 MvPolynomial Finset

lemma memP (k : ℕ) (p : Finset ℕ × Finset ℕ) : p ∈ partitions k ↔
    (∀ i ∈ p.1, i < k) ∧ ∀ i ∈ p.2, i ∈ p.1 ∧ i + 1 ∈ p.1 := by
  obtain ⟨W, B⟩ := p
  simp only [partitions, mem_filter, mem_product, mem_powerset]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨fun i hi => mem_range.1 (h1 hi), h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨fun i hi => mem_range.2 (h1 i hi), fun i hi => ?_⟩, h3⟩
    have := h1 _ (h3 i hi).2
    exact mem_range.2 (by omega)

noncomputable def A (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ p ∈ (partitions k).filter (fun p => k - 1 ∈ p.1), weight p

lemma stepP (n : ℕ) : partitionFunction (n + 1) = partitionFunction n + A (n + 1) := by
  rw [partitionFunction, A, ← sum_filter_add_sum_filter_not (partitions (n+1)) (fun p => n + 1 - 1 ∈ p.1), add_comm]
  congr 1
  unfold partitionFunction
  congr 1
  ext ⟨W, B⟩
  simp only [mem_filter, memP, Nat.add_sub_cancel]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun i hi => ?_, h2⟩
    have := h1 i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 this with h | h
    · exact h
    · exact absurd (h ▸ hi) h3
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i hi => by have := h1 i hi; omega, h2⟩, fun h => by have := h1 n h; omega⟩

lemma stepA (n : ℕ) : A (n + 2) = X 0 * partitionFunction (n + 1) + X 0 * X 1 * A (n + 1) := by
  rw [A, ← sum_filter_add_sum_filter_not _ (fun p => n ∈ p.2), add_comm, partitionFunction, A,
    mul_sum, mul_sum]
  simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega]
  congr 1
  · symm
    apply sum_nbij' (fun p => (insert (n+1) p.1, p.2)) (fun p => (p.1.erase (n+1), p.2))
    · rintro ⟨W, B⟩ h
      simp only [mem_filter, memP] at h ⊢
      refine ⟨⟨⟨fun i hi => ?_, fun i hi => ?_⟩, mem_insert_self _ _⟩, ?_⟩
      · rcases mem_insert.1 hi with rfl | hi
        · omega
        · have := h.1 i hi; omega
      · exact ⟨mem_insert_of_mem (h.2 i hi).1, mem_insert_of_mem (h.2 i hi).2⟩
      · intro hn; have := h.1 _ (h.2 n hn).2; omega
    · rintro ⟨W, B⟩ h
      simp only [mem_filter, memP] at h ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have := h1 i (mem_of_mem_erase hi); have := ne_of_mem_erase hi; omega
      · have hin : i ≠ n := fun e => h4 (e ▸ hi)
        have := h1 _ (h2 i hi).2
        exact ⟨mem_erase.2 ⟨by omega, (h2 i hi).1⟩, mem_erase.2 ⟨by omega, (h2 i hi).2⟩⟩
    · rintro ⟨W, B⟩ h
      simp only [mem_filter, memP] at h
      have : n + 1 ∉ W := fun hh => by have := h.1 _ hh; omega
      simp [erase_insert this]
    · rintro ⟨W, B⟩ h
      simp only [mem_filter, memP] at h
      simp [insert_erase h.1.2]
    · rintro ⟨W, B⟩ h
      simp only [mem_filter, memP] at h
      have : n + 1 ∉ W := fun hh => by have := h.1 _ hh; omega
      simp only [weight, card_insert_of_notMem this, pow_succ]
      ring
  · symm
    apply sum_nbij' (fun p => (insert (n+1) p.1, insert n p.2)) (fun p => (p.1.erase (n+1), p.2.erase n))
    · rintro ⟨W, B⟩ h
      simp only [mem_filter, memP] at h ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine ⟨⟨⟨fun i hi => ?_, fun i hi => ?_⟩, mem_insert_self _ _⟩, mem_insert_self _ _⟩
      · rcases mem_insert.1 hi with rfl | hi
        · omega
        · have := h1 i hi; omega
      · rcases mem_insert.1 hi with rfl | hi
        · exact ⟨mem_insert_of_mem (by simpa using h3), mem_insert_self _ _⟩
        · exact ⟨mem_insert_of_mem (h2 i hi).1, mem_insert_of_mem (h2 i hi).2⟩
    · rintro ⟨W, B⟩ h
      simp only [mem_filter, memP] at h ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
      · have := h1 i (mem_of_mem_erase hi); have := ne_of_mem_erase hi; omega
      · have hin := ne_of_mem_erase hi
        have hi' := mem_of_mem_erase hi
        have := h1 _ (h2 i hi').2
        exact ⟨mem_erase.2 ⟨by omega, (h2 i hi').1⟩, mem_erase.2 ⟨by omega, (h2 i hi').2⟩⟩
      · exact mem_erase.2 ⟨by omega, (h2 n h4).1⟩
    · rintro ⟨W, B⟩ h
      simp only [mem_filter, memP] at h
      have : n + 1 ∉ W := fun hh => by have := h.1.1 _ hh; omega
      have h' : n ∉ B := fun hh => by have := h.1.1 _ (h.1.2 n hh).2; omega
      simp [erase_insert this, erase_insert h']
    · rintro ⟨W, B⟩ h
      simp only [mem_filter, memP] at h
      simp [insert_erase h.1.2, insert_erase h.2]
    · rintro ⟨W, B⟩ h
      simp only [mem_filter, memP] at h
      have : n + 1 ∉ W := fun hh => by have := h.1.1 _ hh; omega
      have h' : n ∉ B := fun hh => by have := h.1.1 _ (h.1.2 n hh).2; omega
      simp only [weight, card_insert_of_notMem this, card_insert_of_notMem h', pow_succ]
      ring

lemma pf0 : partitionFunction 0 = 1 := by
  have : partitions 0 = {(∅, ∅)} := by decide
  simp [partitionFunction, this, weight]

lemma pf1 : partitionFunction 1 = X 0 + 1 := by
  have : partitions 1 = {({0}, ∅), (∅, ∅)} := by decide
  rw [partitionFunction, this, Finset.sum_pair (by decide)]
  simp [weight]

lemma rec3 (n : ℕ) : partitionFunction (n + 2) =
    (1 + X 0 + X 0 * X 1) * partitionFunction (n + 1) - X 0 * X 1 * partitionFunction n := by
  have h1 := stepP (n + 1)
  have h2 := stepA n
  have h3 := stepP n
  linear_combination h1 + h2 - X 0 * X 1 * h3

lemma cass (n : ℕ) : partitionFunction (n + 2) * partitionFunction n =
    X 0 ^ (n + 2) * X 1 ^ (n + 1) + partitionFunction (n + 1) ^ 2 := by
  induction n with
  | zero =>
    rw [rec3, pf0, pf1]; ring
  | succ n ih =>
    have e1 := rec3 (n + 1)
    have e2 := rec3 n
    linear_combination (partitionFunction (n + 1)) * e1 - partitionFunction (n + 2) * e2 + X 0 * X 1 * ih

lemma rec (k : ℕ) (hk : 2 ≤ k) : partitionFunction k * partitionFunction (k - 2) =
        X 0 ^ k * X 1 ^ (k - 1) + partitionFunction (k - 1) ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  simpa [show n + 2 - 1 = n + 1 by omega] using cass n

lemma ne0 (k : ℕ) : partitionFunction k ≠ 0 := by
  intro h
  have := congrArg MvPolynomial.constantCoeff h
  rw [partitionFunction, map_sum] at this
  rw [Finset.sum_eq_single (∅, ∅)] at this
  · simp [weight] at this
  · rintro ⟨W, B⟩ _ hne
    simp only [weight, map_mul, map_pow, constantCoeff_X]
    rcases W.eq_empty_or_nonempty with rfl | hW
    · rcases B.eq_empty_or_nonempty with rfl | hB
      · exact absurd rfl hne
      · simp [zero_pow (Finset.card_pos.2 hB).ne']
    · simp [zero_pow (Finset.card_pos.2 hW).ne']
  · intro h; exact absurd (by simp [partitions]) h
end H

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03699.main := by
  refine ⟨H.rec, fun F h0 h1 hr => ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rw [h0, H.pf0]
    | 1, _ => rw [h1, H.pf1]
    | k+2, ih =>
      have a := hr (k+2) (by omega)
      have b := H.rec (k+2) (by omega)
      simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega] at a b
      rw [ih k (by omega), ih (k+1) (by omega)] at a
      exact mul_right_cancel₀ (H.ne0 k) (a.trans b.symm)
