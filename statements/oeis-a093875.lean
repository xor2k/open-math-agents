import Mathlib

/-!
# A093875: Denominators in Kepler's tree of harmonic fractions.

Source: https://oeis.org/A093875
Credit: @xor2k

Yosu Yurramendi, in the comment section of A093875:
  Conjecture of the comment in detail: a(2n+1) = a(2n), n > 0; a(2n+1) = A071585(n), n >= 0;
  a(2n) = A071585(n), n > 0.

Only the first of the three claims, a(2n+1) = a(2n) for n > 0, is formalized here; it is the
only one that is self-contained. The other two claims relate the sequence to A071585 and are
not part of this statement.

Conventions:
* Kepler's tree of harmonic fractions: the root is 1/1, and each fraction p/q has the left
  child p/(p+q) and the right child q/(p+q). The tree is read row by row, left to right, with
  offset 1: the root has index 1 and the fraction at index n has its left child at index 2n and
  its right child at index 2n+1. `kepler n` is the pair (numerator, denominator) at index n, as
  written in the tree (no reduction is needed, the fractions are in lowest terms), and
  `a n` is its denominator. Index 0 is not part of the sequence (junk value 1/1).
* The claim is stated for every n ≥ 1.

Numerical check: a Python copy of the definition gives, for n = 1..20,
1, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 4, 4, 5, 5, 5, 5, 7, 7, 7 (numerators, A093873:
1, 1, 1, 1, 2, 1, 2, 1, 3, 2, 3, 1, 3, 2, 3, 1, 4, 3, 4, 2). The DATA field of the entry was
not available offline; these agree with the terms of A093875 as remembered.
-/

namespace OMA.S_oeis_a093875

/-- The fraction (numerator, denominator) at index n ≥ 1 of Kepler's tree, read row by row:
1/1 at index 1; p/q at index n has children p/(p+q) at index 2n and q/(p+q) at index 2n+1. -/
def kepler : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | 1 => (1, 1)
  | (n + 2) =>
    if (n + 2) % 2 = 0 then ((kepler ((n + 2) / 2)).1, (kepler ((n + 2) / 2)).1 + (kepler ((n + 2) / 2)).2)
    else ((kepler ((n + 2) / 2)).2, (kepler ((n + 2) / 2)).1 + (kepler ((n + 2) / 2)).2)
decreasing_by all_goals omega

/-- A093875 (offset 1): the denominator of the fraction at index n of Kepler's tree. -/
def a (n : ℕ) : ℕ := (kepler n).2

/-- Yurramendi's conjecture, first claim: a(2n+1) = a(2n) for n > 0. -/
theorem main : ∀ n : ℕ, 0 < n → a (2 * n + 1) = a (2 * n) := by
  sorry

end OMA.S_oeis_a093875
