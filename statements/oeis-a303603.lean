import Mathlib

/-!
# A303603: a(n) is the maximum distance between primes in Goldbach partitions of 2n, or 2n if there are no Goldbach partitions of 2n.

Source: https://oeis.org/A303603
Credit: @xor2k

Comment section of A303603 (the row at hand does not name the author of the comment):
  Conjecture: Only first terms are 0 and all further terms are bigger than 0.
  Excluding a(1), a(n) = 0 iff the only Goldbach partition of 2n is n+n.

Only the second sentence, 'Excluding a(1), a(n) = 0 iff the only Goldbach partition of 2n is n+n',
is formalized here. The first sentence (no zero terms after the first ones) is a separate claim of
Goldbach type and is not part of this statement; neither is the other comment of the entry about
the Goldbach Strong Conjecture.

Conventions:
* A Goldbach partition of 2n is a pair of primes p ≤ q with p + q = 2n; its distance is q - p.
* Offset 1. If 2n has a Goldbach partition, a(n) is the maximum of q - p over all of them (the
  supremum in ℕ of a nonempty set bounded by 2n); if 2n has no Goldbach partition, a(n) = 2n, as
  in the title of the entry. In particular a(1) = 2.
* 'The only Goldbach partition of 2n is n+n' is read as: n + n is a Goldbach partition of 2n
  (that is, n is prime) and every Goldbach partition (p, q) of 2n has p = n and q = n.
* 'Excluding a(1)' is read as: the equivalence is stated for every n ≥ 2.

Numerical check: a Python copy of the definition gives
2, 0, 0, 2, 4, 2, 8, 10, 8, 14, 16, 14, 20, 18, 16, 26, 28, 26, 24, 34 for n = 1..20.
The DATA field of the entry was not available offline for comparison; the terms a(1) = 2 and
a(2) = a(3) = 0 agree with the title and with 'only first terms are 0'.
-/

namespace OMA.S_oeis_a303603

/-- (p, q) is a Goldbach partition of 2n: primes p ≤ q with p + q = 2n. -/
def IsGoldbachPartition (n p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 2 * n

/-- The set of distances q - p of the Goldbach partitions of 2n. -/
def distances (n : ℕ) : Set ℕ :=
  {d | ∃ p q : ℕ, IsGoldbachPartition n p q ∧ d = q - p}

open Classical in
/-- A303603 (offset 1): the maximum distance between the primes in the Goldbach partitions of 2n,
or 2n if there are no Goldbach partitions of 2n. -/
noncomputable def a (n : ℕ) : ℕ :=
  if ∃ p q : ℕ, IsGoldbachPartition n p q then sSup (distances n) else 2 * n

/-- Excluding a(1), a(n) = 0 iff the only Goldbach partition of 2n is n+n. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    (a n = 0 ↔ (IsGoldbachPartition n n n ∧
      ∀ p q : ℕ, IsGoldbachPartition n p q → p = n ∧ q = n)) := by
  sorry

end OMA.S_oeis_a303603
