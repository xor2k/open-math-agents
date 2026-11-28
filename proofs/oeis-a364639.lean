import OMAStatements.S_oeis_a364639
import Mathlib

namespace A364639Proof

open OMA.S_oeis_a364639

lemma c_shift (n k : ℕ) (hk : 1 ≤ k) : c (n + k * (k + 1)) k = c n k + (k + 1) := by
  unfold c
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have h : (((n + k * (k + 1) : ℕ) : ℚ) + 1) / k - ((k : ℚ) + 1) / 2
      = (((n : ℚ) + 1) / k - ((k : ℚ) + 1) / 2) + (((k : ℤ) + 1 : ℤ) : ℚ) := by
    push_cast
    field_simp
    ring
  rw [h, Int.ceil_add_intCast]

lemma c_shift' (n k : ℕ) : c (n + k * (k + 1)) (k + 1) = c n (k + 1) + k := by
  unfold c
  have hk0 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h : (((n + k * (k + 1) : ℕ) : ℚ) + 1) / ((k + 1 : ℕ) : ℚ) - (((k + 1 : ℕ) : ℚ) + 1) / 2
      = (((n : ℚ) + 1) / ((k + 1 : ℕ) : ℚ) - (((k + 1 : ℕ) : ℚ) + 1) / 2) + (((k : ℤ) : ℤ) : ℚ) := by
    push_cast
    field_simp
    ring
  rw [h, Int.ceil_add_intCast]

lemma A_shift (n k : ℕ) (hk : 1 ≤ k) (h : k * (k + 1) ≤ 2 * n) :
    A (n + k * (k + 1)) k = A n k + 1 := by
  unfold A
  rw [if_pos ⟨hk, by omega⟩, if_pos ⟨hk, h⟩, c_shift n k hk, c_shift' n k]
  ring

theorem sol : type_of% @OMA.S_oeis_a364639.main := by
  intro k hk
  obtain ⟨t, ht⟩ : ∃ t, k * (k + 1) = 2 * t := by
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
    exact ⟨m, by omega⟩
  have htdiv : k * (k + 1) / 2 = t := by omega
  have hk2 : 2 ≤ k * (k + 1) := by nlinarith
  rw [htdiv]
  constructor
  · unfold T A
    rw [if_pos ⟨hk, by omega⟩, if_neg (by omega)]
    have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have htq : (t : ℚ) = (k : ℚ) * (k + 1) / 2 := by
      have : ((k * (k + 1) : ℕ) : ℚ) = ((2 * t : ℕ) : ℚ) := by rw [ht]
      push_cast at this
      linarith
    have h1 : c t k = 1 := by
      unfold c
      have e : ((t : ℚ) + 1) / k - ((k : ℚ) + 1) / 2 = 1 / k := by
        rw [htq]; field_simp; ring
      rw [e, Int.ceil_eq_iff]
      constructor
      · simp; positivity
      · push_cast; rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : c t (k + 1) = 0 := by
      unfold c
      have e : ((t : ℚ) + 1) / ((k + 1 : ℕ) : ℚ) - (((k + 1 : ℕ) : ℚ) + 1) / 2
          = 1 / ((k : ℚ) + 1) - 1 := by
        rw [htq]; push_cast; field_simp; ring
      rw [e, Int.ceil_eq_iff]
      constructor
      · simp; positivity
      · push_cast
        have : 1 / ((k : ℚ) + 1) ≤ 1 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
    rw [h1, h2]; ring
  · intro n hn
    unfold T
    have e : n + k * (k + 1) - 1 = (n - 1) + k * (k + 1) := by omega
    rw [e, A_shift n k hk (by omega), A_shift (n - 1) k hk (by omega)]
    ring

end A364639Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a364639.main := A364639Proof.sol
