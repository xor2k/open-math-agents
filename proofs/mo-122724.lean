import OMAStatements.S_mo_122724
import Mathlib

open OMA.S_mo_122724

namespace PeriodProof

lemma reflected (d j : ℕ) (h : j ≤ 2 * d) :
    signPow (2 * d - j) = signPow j := by
  unfold signPow
  rw [show (2 * d - j) % 2 = j % 2 by omega]

lemma asSum (f : ℕ → ℤ) (n : ℕ) :
    sumUpTo f n = ∑ j ∈ Finset.range (n + 1), f j := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, ih, Finset.sum_range_succ _ (n + 1)]

lemma symmetry (d : ℕ) (p q : ℕ → ℤ) :
    periodPairing (2 * d) p q = periodPairing (2 * d) q p := by
  unfold periodPairing
  rw [asSum, asSum, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self h, reflected d j h]
  ring

end PeriodProof

open PeriodProof

theorem OMA.solution : type_of% @OMA.S_mo_122724.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro d p m
    refine ⟨?_, ?_, ?_⟩
    · intro h
      simp only [actS, if_pos h, if_pos (Nat.sub_le (2 * d) m),
        Nat.sub_sub_self h, reflected d m h]
      unfold signPow
      split <;> ring
    · unfold actConj signPow
      split <;> ring
    · by_cases h : m ≤ 2 * d
      · simp only [actConj, actS, if_pos h, reflected d m h]
      · simp [actConj, actS, h]
  · intro d p m
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold evenPart oddPart
      ring
    · unfold evenPart actConj signPow
      by_cases k : m % 2 = 0 <;> simp only [k, ↓reduceIte] <;> ring
    · unfold oddPart actConj signPow
      by_cases k : m % 2 = 0 <;> simp only [k, ↓reduceIte] <;> ring
    · intro h
      simp [evenPart, actConj, signPow, h]
    · intro h
      simp [oddPart, actConj, signPow, h]
    · intro H
      have e := H m
      by_cases h : m ≤ 2 * d
      · simp only [evenPart, oddPart, actS, actConj, if_pos h, reflected d m h] at e ⊢
        by_cases k : m % 2 = 0 <;> simp only [signPow, k, ↓reduceIte] at e ⊢ <;> constructor <;> linarith
      · simp [actS, h] at e
        simp [evenPart, oddPart, actConj, actS, h, e]
  · intro d p q
    refine ⟨symmetry d p q, ?_, ?_, ?_⟩
    · rw [symmetry d p q]
      unfold periodPairing
      rw [asSum, asSum]
      apply Finset.sum_congr rfl
      intro j hj
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simp only [actS, if_pos h, if_pos (Nat.sub_le (2 * d) j),
        Nat.sub_sub_self h, reflected d j h]
      unfold signPow
      split <;> ring
    · unfold periodPairing
      rw [asSum, asSum]
      apply Finset.sum_congr rfl
      intro j hj
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simp only [actConj, reflected d j h]
      unfold signPow
      split <;> ring
    · intro hp hq
      unfold periodPairing
      rw [asSum]
      apply Finset.sum_eq_zero
      intro j hj
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have a := hp j
      have b := hq (2 * d - j)
      simp only [actConj, reflected d j h] at a b
      by_cases e : j % 2 = 0
      · have z : q (2 * d - j) = 0 := by
          simp [signPow, e] at b
          omega
        simp [z]
      · have z : p j = 0 := by
          simp [signPow, e] at a
          omega
        simp [z]
  · intro w c₁ c₂ p q
    unfold periodPairing
    rw [asSum, asSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro d p
    simp only [actS, if_pos (show d ≤ 2 * d by omega), show 2 * d - d = d by omega]
    constructor
    · intro h
      simp [signPow, h]
      <;> omega
    · intro h
      simp [signPow, h]
