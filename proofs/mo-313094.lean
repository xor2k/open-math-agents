import OMAStatements.S_mo_313094
import Mathlib.Tactic

open OMA.S_mo_313094

theorem OMA.solution : type_of% @OMA.S_mo_313094.main := by
  have hsum (a b c : ℕ) :
      eulerChar a b c + signature b c = 2 * (1 - (a : ℤ) + b) := by
    unfold eulerChar signature
    ring
  have hdim (N : ℕ) (Q : ℤ) (a b c : ℕ) :
      ahsVirtualDim N Q a b c =
        4 * (N : ℤ) * Q - ((N : ℤ) ^ 2 - 1) * (1 - (a : ℤ) + b) := by
    unfold ahsVirtualDim
    rw [hsum, Int.mul_ediv_cancel_left _ (by decide)]
  have hcoef (N : ℕ) (hN : 2 ≤ N) : 1 ≤ (N : ℤ) ^ 2 - 1 := by
    have h : (2 : ℤ) ≤ N := by omega
    nlinarith
  refine ⟨?_, hdim, ?_, ?_, ?_⟩
  · intro a b c
    exact ⟨hsum a b c, 1 - (a : ℤ) + b, hsum a b c⟩
  · intro N hN
    refine ⟨(N : ℤ) ^ 2 - 1, 4 * N - 1, lt_of_lt_of_le zero_lt_one (hcoef N hN), ?_⟩
    have hsub : ((4 * N - 1 : ℕ) : ℤ) = 4 * (N : ℤ) - 1 := by omega
    rw [hdim, hsub, Nat.cast_zero]
    ring
  · intro N Q a b c
    rw [hdim, sub_lt_zero]
  · intro N Q M hN
    let k := (4 * (N : ℤ) * Q - M).toNat
    refine ⟨k, ?_⟩
    rw [hdim, Nat.cast_zero, sub_zero]
    have hk : 4 * (N : ℤ) * Q - M ≤ (k : ℤ) := by
      unfold k
      omega
    have hmul : 1 + (k : ℤ) ≤ ((N : ℤ) ^ 2 - 1) * (1 + (k : ℤ)) :=
      le_mul_of_one_le_left (by positivity) (hcoef N hN)
    omega
