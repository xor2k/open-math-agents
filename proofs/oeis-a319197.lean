import OMAStatements.S_oeis_a319197
import Mathlib

namespace OMA.P_oeis_a319197

open OMA.S_oeis_a319197

theorem a_pos (t : ℕ) : 1 ≤ a (t + 4) := by
  induction t with
  | zero => simp [a]
  | succ t ih =>
    have h : a (t + 5) = 2 * a (t + 4) ^ 2 - 1 := by simp [a]
    have h2 : 1 ≤ a (t + 4) ^ 2 := Nat.one_le_pow _ _ ih
    show 1 ≤ a (t + 5)
    omega

theorem a_succ (t : ℕ) : (a (t + 5) : ℤ) = 2 * (a (t + 4) : ℤ) ^ 2 - 1 := by
  have h : a (t + 5) = 2 * a (t + 4) ^ 2 - 1 := by simp [a]
  have h2 : 1 ≤ a (t + 4) ^ 2 := Nat.one_le_pow _ _ (a_pos t)
  have h3 : a (t + 5) + 1 = 2 * a (t + 4) ^ 2 := by omega
  have h4 : ((a (t + 5) + 1 : ℕ) : ℤ) = ((2 * a (t + 4) ^ 2 : ℕ) : ℤ) := by rw [h3]
  push_cast at h4
  linarith

theorem key (t : ℕ) :
    ((Nat.fib (2 ^ (t + 1) * 3 + 1) : ℤ) ^ 2
        - (Nat.fib (2 ^ (t + 1) * 3) : ℤ) * (Nat.fib (2 ^ (t + 1) * 3 + 1) : ℤ)
        - (Nat.fib (2 ^ (t + 1) * 3) : ℤ) ^ 2 = 1) ∧
    (2 * (Nat.fib (2 ^ (t + 1) * 3 + 1) : ℤ) - (Nat.fib (2 ^ (t + 1) * 3) : ℤ)
        = 2 * (a (t + 4) : ℤ)) ∧
    ((Nat.fib (2 ^ (t + 1) * 3) : ℤ)
        = 2 ^ (t + 3) * ∏ j ∈ Finset.Icc 3 (t + 3), (a j : ℤ)) := by
  induction t with
  | zero =>
    have h6 : Nat.fib 6 = 8 := by decide
    have h7 : Nat.fib 7 = 13 := by decide
    refine ⟨?_, ?_, ?_⟩
    · norm_num [h6, h7]
    · norm_num [h6, h7, a]
    · norm_num [h6, a]
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hk : 2 ^ (t + 1 + 1) * 3 = 2 * (2 ^ (t + 1) * 3) := by ring
    rw [hk]
    generalize 2 ^ (t + 1) * 3 = k at h1 h2 h3 ⊢
    have hle : Nat.fib k ≤ 2 * Nat.fib (k + 1) := by
      have := Nat.fib_le_fib_succ (n := k)
      omega
    have e1 : (Nat.fib (2 * k) : ℤ)
        = (Nat.fib k : ℤ) * (2 * (Nat.fib (k + 1) : ℤ) - (Nat.fib k : ℤ)) := by
      rw [Nat.fib_two_mul]
      push_cast [Nat.cast_sub hle]
      ring
    have e2 : (Nat.fib (2 * k + 1) : ℤ)
        = (Nat.fib (k + 1) : ℤ) ^ 2 + (Nat.fib k : ℤ) ^ 2 := by
      rw [Nat.fib_two_mul_add_one]
      push_cast
      ring
    rw [e1, e2]
    generalize (Nat.fib k : ℤ) = x at h1 h2 h3 ⊢
    generalize (Nat.fib (k + 1) : ℤ) = y at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (y ^ 2 - x * y - x ^ 2 + 1) * h1
    · have := a_succ t
      rw [show t + 1 + 4 = t + 5 by ring, this]
      linear_combination (-2) * h1 + (2 * y - x + 2 * (a (t + 4) : ℤ)) * h2
    · rw [show t + 1 + 3 = t + 4 by ring, Finset.prod_Icc_succ_top (by omega), h2,
        ← show t + 3 + 1 = t + 4 by ring]
      rw [h3]
      ring

theorem prod_eq (n : ℕ) (hn : 3 ≤ n) :
    Nat.fib (2 ^ (n - 2) * 3) = 2 ^ n * ∏ j ∈ Finset.Icc 3 n, a j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := (key t).2.2
  rw [show t + 3 - 2 = t + 1 by omega]
  exact_mod_cast h

end OMA.P_oeis_a319197

theorem OMA.solution : type_of% @OMA.S_oeis_a319197.main := by
  intro n hn
  have h := OMA.P_oeis_a319197.prod_eq n hn
  have hd : ∀ m : ℕ, (2 ^ n * ∏ j ∈ Finset.Icc 3 n, OMA.S_oeis_a319197.a j) ∣
      Nat.fib (2 ^ (n - 2) * 3 * m) := by
    intro m
    rw [← h]
    exact Nat.fib_dvd _ _ (Dvd.intro _ rfl)
  exact ⟨fun m => (Dvd.intro _ rfl).trans (hd m), hd, h⟩
