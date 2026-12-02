import OMAReductions.R_oeis_a391037_R1
import Mathlib

open OMA.S_oeis_a391037 (OneOrOddPrime)

private def candidates : List ℕ :=
  [1, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private theorem candidate_good {p : ℕ} (hp : p ∈ candidates) : OneOrOddPrime p := by
  change p = 1 ∨ p.Prime ∧ Odd p
  have h : candidates.all (fun p => decide (p = 1 ∨ p.Prime ∧ Odd p)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

/-- Shift the set of occupied bit positions by each attainable offset and take the union. -/
private def addOffsets (values : List ℕ) (f : ℕ → ℕ) (bits : ℕ) : ℕ :=
  values.foldr (fun p rest => (bits <<< f p) ||| rest) 0

private theorem exists_of_testBit_addOffsets {values : List ℕ} {f : ℕ → ℕ} {bits n : ℕ}
    (h : (addOffsets values f bits).testBit n = true) :
    ∃ p ∈ values, ∃ m, bits.testBit m = true ∧ n = f p + m := by
  induction values with
  | nil => simp [addOffsets] at h
  | cons p values ih =>
      simp only [addOffsets, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true_iff] at h
      rcases h with hp | hrest
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff] at hp
        exact ⟨p, List.mem_cons_self, n - f p, hp.2,
          (Nat.add_sub_of_le (of_decide_eq_true hp.1)).symm⟩
      · obtain ⟨q, hq, m, hm, he⟩ := ih hrest
        exact ⟨q, List.mem_cons_of_mem _ hq, m, hm, he⟩

private def sumBits (c : ℕ) : ℕ :=
  addOffsets (candidates.take 4) (fun p => c * ((p - 1) / 2) ^ 4) <|
    addOffsets candidates (fun q => (q - 1) ^ 2 / 2) <|
      addOffsets candidates (fun r => (r - 1) ^ 2 / 4) <|
        addOffsets candidates (fun s => (s + 1) ^ 2 / 4) 1

/-- The occupied bit positions are the integers from 1 through 512. -/
private def rangeBits : ℕ := ((1 <<< 512) - 1) <<< 1

private theorem sumBits_covers {c : ℕ} (hc : c ∈ ({1, 5, 7} : Set ℕ)) :
    sumBits c &&& rangeBits = rangeBits := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl <;> decide

private theorem testBit_sumBits {c n : ℕ} (hc : c ∈ ({1, 5, 7} : Set ℕ))
    (hn : 0 < n) (hnmax : n ≤ 512) : (sumBits c).testBit n = true := by
  have h := congrArg (fun bits : ℕ => bits.testBit n) (sumBits_covers hc)
  have hr : rangeBits.testBit n = true := by
    have hbits (k : ℕ) : ((1 <<< k) - 1).testBit (n - 1) = decide (n - 1 < k) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    rw [rangeBits, Nat.testBit_shiftLeft, hbits]
    have hle : 1 ≤ n := hn
    have hlt : n - 1 < 512 := by omega
    simp [hle, hlt]
  simpa only [Nat.testBit_and, hr, Bool.and_true] using h

theorem OMA.solution : OMA.R_oeis_a391037_R1.H1 := by
  intro c hc n hn hnmax
  have h := testBit_sumBits hc hn hnmax
  unfold sumBits at h
  obtain ⟨p, hp, _, h₁, rfl⟩ := exists_of_testBit_addOffsets h
  obtain ⟨q, hq, _, h₂, rfl⟩ := exists_of_testBit_addOffsets h₁
  obtain ⟨r, hr, _, h₃, rfl⟩ := exists_of_testBit_addOffsets h₂
  obtain ⟨s, hs, m, h₄, rfl⟩ := exists_of_testBit_addOffsets h₃
  have hm := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h₄
  exact ⟨p, q, r, s, candidate_good (List.mem_of_mem_take hp), candidate_good hq,
    candidate_good hr, candidate_good hs, by simp only [hm, Nat.add_zero, Nat.add_assoc]⟩
