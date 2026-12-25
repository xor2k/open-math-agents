import OMAStatements.S_mo_371789
import Mathlib

open OMA.S_mo_371789

theorem OMA.solution : type_of% @OMA.S_mo_371789.main := by
  have hcoeff : ∀ (n k : ℕ),
      ((1 + (Polynomial.X : Polynomial ℤ)) ^ (n + 1)).coeff k = ((n + 1).choose k : ℤ) := by
    intro n k
    rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
    by_cases hkn : k ≤ n + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk
        simp [Polynomial.coeff_X_pow, hrk.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Finset.sum_eq_zero]
      · simp [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k)]
      · intro r hr
        have hrk : r ≠ k := by
          have := Finset.mem_range.mp hr; omega
        simp [Polynomial.coeff_X_pow, hrk.symm]
  refine ⟨?_, ?_, hcoeff, ?_⟩
  · intro n p hp hpn
    have hid : n.choose p * p = n * (n - 1).choose (p - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (p - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hp1 : p - 1 + 1 = p := by omega
      rw [hn1, hp1] at h
      linarith
    refine ⟨by linarith, Nat.choose_pos (by omega)⟩
  · intro n hn
    exact ⟨Nat.choose_one_right n, Nat.choose_zero_right _, Nat.choose_self n, Nat.choose_self _⟩
  · intro n hn
    refine ⟨?_, ?_⟩
    · rw [hcoeff n 1, Nat.choose_one_right]; push_cast; rfl
    · rw [hcoeff n n, show (n + 1).choose n = (n + 1).choose 1 by
        rw [← Nat.choose_symm (by omega : n ≤ n + 1)]; simp]
      rw [Nat.choose_one_right]; push_cast; rfl
