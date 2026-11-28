import Mathlib

/-!
# A319197: All entries from a(3) to a(n) appear in addition to 2^n as factors in the conjectured factorization of Fibonacci(2^(n-2)*3*m) for n >= 3 and m >= 0.

Source: https://oeis.org/A319197
Credit: @xor2k

Comments and formula section of A319197 (the author of the entry; no name is attached in the text):
  It appears that Fibonacci(2^(n-2)*3*m)/(2^n) is a nonnegative integer for n >= 3 and all m >= 0.
  The remaining factor for n >= 3 is given by A(n) := Product_{j=3..n} a(j). For n = 3 and 4 see
  A049660 and A253368, respectively. Thus the conjecture is that
  I(n; m) := Fibonacci(2^(n-2)*3*m) / ((2^n)*A(n)) is a nonnegative integer for all m >= 0.
  This is best possible for all m (because for m = 1 this becomes 1); special m may allow more
  factors.
  I(n; m) := F(2^(n-2)*3*m) / ((2^n)* Product_{j=3..n} a(j)) is conjectured to be a nonnegative
  integer for n >= 3 and all m >= 0, where F = A000045. There are no more factors > 1 for all
  m >= 0 because I(n, 1) = 1.

`main` states, for every n >= 3, all three assertions of this text:
1. 2^n divides Fibonacci(2^(n-2)*3*m) for all m >= 0 (the first sentence);
2. 2^n * Product_{j=3..n} a(j) divides Fibonacci(2^(n-2)*3*m) for all m >= 0 (the conjecture);
3. I(n, 1) = 1, that is Fibonacci(2^(n-2)*3) = 2^n * Product_{j=3..n} a(j) (the normalization).

Conventions:
* The name of the entry does not give a formula for a(n); the text determines the sequence by
  I(n, 1) = 1 for all n >= 3, which forces a(3) = F(6)/8 = 1 and
  a(n) = 2 * F(3*2^(n-2)) / F(3*2^(n-3)) / 2 = L(3*2^(n-3))/2 for n >= 4 (L the Lucas numbers).
  The definition below uses the equivalent integer recurrence a(3) = 1, a(4) = 9,
  a(n+1) = 2*a(n)^2 - 1 for n >= 4 (from L(2k) = L(k)^2 - 2 for even k). Part 3 of `main` is
  exactly I(n, 1) = 1 for all n >= 3, and it determines a(n) for n >= 3 uniquely, so a reviewer
  need not trust the recurrence: any other choice of `a` would make part 3 false.
* Offset 3. The values `a 0`, `a 1`, `a 2` are not part of the sequence; they are set to 0 and are
  never used (the product runs over `Finset.Icc 3 n`).
* *is a nonnegative integer* is stated as divisibility in ℕ. The subtraction n - 2 is exact since
  n >= 3. The natural subtraction in 2 * a(n)^2 - 1 is exact since a(n) >= 1 for n >= 3.

Numerical check: a Python copy of the definition gives a(3..8) = 1, 9, 161, 51841, 5374978561,
57780789062419261441; parts 1 to 3 were checked for 3 <= n <= 11 and 0 <= m <= 5, and
2*a(n) = L(3*2^(n-3)) for 4 <= n <= 11. The DATA field of the entry is not available offline;
these terms agree with my memory of it (1, 9, 161, 51841, ...), and with A049660 = F(6m)/8 and
A253368 = F(12m)/144 = F(12m)/(2^4 * 1 * 9) cited in the text.
-/

namespace OMA.S_oeis_a319197

/-- A319197 (offset 3): a(3) = 1, a(4) = 9, a(n+1) = 2*a(n)^2 - 1 for n ≥ 4. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 9
  | (n + 5) => 2 * a (n + 4) ^ 2 - 1

/-- The factorization of Fibonacci(2^(n-2)*3*m) of A319197, for n ≥ 3 and all m ≥ 0. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ m : ℕ, 2 ^ n ∣ Nat.fib (2 ^ (n - 2) * 3 * m)) ∧
    (∀ m : ℕ, (2 ^ n * ∏ j ∈ Finset.Icc 3 n, a j) ∣ Nat.fib (2 ^ (n - 2) * 3 * m)) ∧
    Nat.fib (2 ^ (n - 2) * 3) = 2 ^ n * ∏ j ∈ Finset.Icc 3 n, a j := by
  sorry

end OMA.S_oeis_a319197
