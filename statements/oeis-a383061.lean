import Mathlib

/-!
# A383061: numbers with an odd digit d immediately preceded by a digit >= d

Source: https://oeis.org/A383061
Credit: @xor2k

A383061 (offset 1): Positive integers that contain an odd digit d immediately preceded by a digit >= d.

Paolo Xausa (Apr 18 2025), comment in A383061:
  Conjecture: these are the numbers missing from A383059.

A383059 (offset 1): Lexicographically earliest sequence of distinct nonnegative integers such that if a digit d
in the digit stream (ignoring commas) is odd, the previous digit is < d.

Conventions:
- `dig k` is the list of decimal digits of `k`, most significant first; `dig 0 = [0]` (the number 0 is written
  with the single digit 0, as in the entry's programs `IntegerDigits` and `str`).
- `R x y` says: if the digit `y` is odd, then the digit `x` before it is smaller, `x < y`. A digit list
  satisfies the rule of A383059 iff `List.IsChain R` holds for it (every pair of adjacent digits satisfies `R`).
  The first digit of the whole stream has no previous digit, so no condition applies to it.
- `stream L` is the digit stream of the list `L` of terms: the digits of the terms concatenated, ignoring commas.
- A383059 is defined by the greedy rule (strong recursion on the length of the prefix): `pre n` is the list
  `[a(1), ..., a(n)]` of the first `n` terms, `pre 0 = []`, and the next term is the least `k` with `k ∉ pre n`
  (distinct) such that the digit stream of `pre n ++ [k]` satisfies the rule; it is written as `sInf` of that set
  of naturals. Nonnegative integers are the naturals `ℕ`. `a n` is the last entry of `pre n` (offset 1); `a 0 = 0`
  is a junk value outside the offset, only `n ≥ 1` is used.
- Why the greedy rule gives the lexicographically earliest sequence: every finite list of distinct terms whose
  digit stream satisfies the rule can be extended. Take `k = 2 * 10 ^ M` with `M` so large that `k` is larger than
  every entry of the list; its digits are `2, 0, ..., 0`, all even, so no new condition can fail. So the set
  above is never empty and `sInf` is its least element; no admissible prefix is a dead end, so taking the least
  admissible term at each step gives the lexicographically earliest infinite sequence.
- A383061 is the set of `k ≥ 1` such that some odd digit `d` of `k` is immediately preceded (in the decimal
  writing of `k`) by a digit `e ≥ d`: the two-digit list `[e, d]` is a contiguous sublist (`<:+:`) of `dig k`.
- The numbers missing from A383059 are the `m : ℕ` with `a n ≠ m` for every `n ≥ 1`. The claim is stated for
  every natural `m`: `m` is missing from A383059 iff `m` is a term of A383061 (for `m = 0` both sides are false:
  `a 1 = 0` and A383061 has only positive terms).

Numerical check: a Python copy of these definitions (the whole-stream condition, as written here) gives
0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 10, 12, 22, 23, 24, 25, 26, 27, 28, ... for A383059; compared with DATA:
identical for all 70 terms of the entry. The set A383061 below 200 is 11, 21, 31, 33, 41, 43, 51, 53, 55, 61,
... , 199; compared with DATA: identical for all 59 terms of the entry.
-/

namespace OMA.S_oeis_a383061

/-- The decimal digits of `k`, most significant first; `dig 0 = [0]`. -/
def dig (k : ℕ) : List ℕ := if k = 0 then [0] else (Nat.digits 10 k).reverse

/-- The rule for two adjacent digits: if the digit `y` is odd, the previous digit `x` is smaller. -/
def R (x y : ℕ) : Prop := Odd y → x < y

/-- The digit stream of a list of terms (concatenated digits, ignoring commas). -/
def stream (L : List ℕ) : List ℕ := L.flatMap dig

/-- `pre n` is the list `[a(1), ..., a(n)]` of the first `n` terms of A383059 (greedy rule). -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [sInf {k : ℕ | k ∉ pre n ∧ List.IsChain R (stream (pre n ++ [k]))}]

/-- A383059 (offset 1): `a n` is the last entry of `pre n`. -/
noncomputable def a (n : ℕ) : ℕ := (pre n).getLastD 0

/-- A383061: positive integers that contain an odd digit `d` immediately preceded by a digit `e ≥ d`. -/
def A383061 : Set ℕ := {k | 0 < k ∧ ∃ e d : ℕ, [e, d] <:+: dig k ∧ Odd d ∧ d ≤ e}

/-- Xausa's conjecture: the numbers missing from A383059 are exactly the terms of A383061. -/
theorem main : ∀ m : ℕ, (¬ ∃ n : ℕ, 1 ≤ n ∧ a n = m) ↔ m ∈ A383061 := by
  sorry

end OMA.S_oeis_a383061
