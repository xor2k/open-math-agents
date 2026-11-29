import Mathlib

/-!
# A221280: Numbers m such that lambda(m) = lambda(m+1), where lambda(n) = A008836(n) is the Liouville function.

Source: https://oeis.org/A221280
Credit: @xor2k

First comment of the entry (unsigned, so by the author of the entry, Charles R Greathouse IV,
Jan 09 2013):
  Sequence is infinite. Density is conjecturally 1/2; it is easy to show that the density is at
  least 1/4 (one of k, 2k, and 2k+1 is in this sequence).

What is stated here: the three facts asserted by that comment, as one conjunction:
  (1) the sequence is infinite;
  (2) for every k ≥ 1, one of k, 2k, 2k+1 is in the sequence;
  (3) the density is at least 1/4.
LEFT OUT, because it is an open conjecture: 'Density is conjecturally 1/2' (it would follow from
the Chowla conjecture for two-point correlations of lambda and is not known). This file does NOT
state or settle that conjecture; it only states the remarks the entry calls easy.
Also left out: the separate comment of Jon Maiga (Jan 03 2019) on triangular numbers.

Conventions (review flags):
* lambda is defined by its own entry A008836, lambda(n) = (-1)^k with k the number of primes
  dividing n counted with multiplicity (`ArithmeticFunction.cardFactors`), for n ≥ 1.
* The sequence is stated as the set S of its terms (positive m with lambda(m) = lambda(m+1));
  none of the three facts refers to the index of a term, so the offset 1 plays no role.
* (2) is stated for k ≥ 1 (the terms are positive integers).
* (3): the natural density of S is not known to exist, so 'the density is at least 1/4' is read as
  a statement on the lower density: for every ε > 0, for all sufficiently large N the number
  `count N` of terms in [1, N] is at least (1/4 - ε) * N. (This is liminf count(N)/N ≥ 1/4.)

Numerical check: a Python copy of the definition gives 2, 7, 9, 11, 12, 14, 15, 17, 18, 19, 21, 24,
25, 27, 28, 29, 30, 31, 33, 34, ... ; compared with DATA: identical for all 67 terms of the entry.
Claim (2) checked for all k < 30000, and 4 * count N + 3 ≥ N for all N ≤ 60000.
-/

namespace OMA.S_oeis_a221280

/-- A008836, Liouville's function: lambda(n) = (-1)^Ω(n), Ω(n) the number of prime factors of n
counted with multiplicity. -/
def lam (n : ℕ) : ℤ := (-1) ^ ArithmeticFunction.cardFactors n

/-- A221280 as a set: the positive m with lambda(m) = lambda(m+1). -/
def S : Set ℕ := {m | 0 < m ∧ lam m = lam (m + 1)}

/-- The number of terms of A221280 in [1, N]. -/
def count (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter fun m => lam m = lam (m + 1)).card

/-- The sequence is infinite; one of k, 2k, 2k+1 is a term for every k ≥ 1; the lower density is
at least 1/4. -/
theorem main : S.Infinite ∧
    (∀ k : ℕ, 1 ≤ k → k ∈ S ∨ 2 * k ∈ S ∨ 2 * k + 1 ∈ S) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (1 / 4 - ε) * (N : ℝ) ≤ (count N : ℝ)) := by
  sorry

end OMA.S_oeis_a221280
