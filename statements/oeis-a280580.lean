import Mathlib

/-!
# A280580: Triangle read by rows: T(n,k) = binomial(2*n,2*k)*binomial(2*n-2*k,n-k)/(n+1-k) for 0<=k<=n.

Source: https://oeis.org/A280580
Credit: @xor2k

Werner Schulte (Jan 05 2017), in the formula section of A280580:
  Conjectures: (1) Sum_{k=0..n} (-1)^k*T(n,k)*A238390(k) = A000007(n);

Scope: the catalogue row consists of conjecture (1) only, and only (1) is stated here. The entry
goes on with two further, separately numbered conjectures, (2) on antidiagonal sums and (3) on the
matrix inverse; they are not part of the row and are not stated.

Conventions:
* `T n k` is the name of A280580 verbatim, binomial(2n,2k) * binomial(2n-2k,n-k) / (n+1-k), in ℕ
  (offset 0, rows n ≥ 0, 0 ≤ k ≤ n). The division is exact, since binomial(2m,m)/(m+1) is the
  Catalan number A000108(m); so T(n,k) = binomial(2n,2k) * A000108(n-k), as in the entry.
* A238390 (offset 0) is defined by its own name, E.g.f.: x / BesselJ(1, 2*x) (even powers only).
  The Bessel function has the expansion J_1(z) = Sum_{m ≥ 0} (-1)^m (z/2)^(2m+1) / (m! (m+1)!),
  so J_1(2x)/x = Sum_{m ≥ 0} (-1)^m x^(2m) / (m! (m+1)!) is the series `E` below in the variable
  y = x^2, an explicit power series over ℚ with constant term 1 (this is also the series written
  out in the first comment of A238390). Hence x / J_1(2x) = 1/E(x^2) has even powers only, and
  A238390(k) = (2k)! * [x^(2k)] x/J_1(2x) = (2k)! * [y^k] 1/E(y), the Maple program of that entry.
  `E⁻¹` is the inverse in the ring of formal power series over ℚ; `b k` is A238390(k) as a
  rational number (it is an integer, which is not needed for the statement).
* A000007(n) = 0^n is 1 for n = 0 and 0 for n > 0.
* The identity is stated in ℚ for every n ≥ 0.

Numerical check (Python, exact rationals, a copy of the definitions below):
* T, rows 0..9 flattened: 1, 1, 1, 2, 6, 1, 5, 30, 15, 1, 14, 140, 140, 28, 1, 42, 630, 1050, 420,
  45, 1, 132, 2772, ..., 4862, 218790, 1312740, 2450448, 1837836, 612612, 92820, 6120, 153, 1;
  compared with DATA of A280580: identical for all 55 terms.
* b: 1, 1, 4, 35, 546, 13482, 485892, 24108513, 1576676530, 131451399794, 13609184032808,
  1712978776719938, 257612765775847132, 45620136452519144700, 9396239458048330569840,
  2227147531572856811691105, 601916577165056911293330930, 183994483721828524163677628370;
  compared with DATA of A238390: identical for all 18 terms.
* The identity holds for all n < 40.
-/

namespace OMA.S_oeis_a280580

open PowerSeries

/-- A280580: T(n,k) = binomial(2n,2k) * binomial(2n-2k,n-k) / (n+1-k). -/
def T (n k : ℕ) : ℕ := (2 * n).choose (2 * k) * (2 * n - 2 * k).choose (n - k) / (n + 1 - k)

/-- `E(y) = ∑_{m ≥ 0} (-1)^m y^m / (m! (m+1)!)`, so that `J₁(2x)/x = E(x²)`. -/
noncomputable def E : PowerSeries ℚ :=
  PowerSeries.mk fun m => (-1) ^ m / ((m.factorial : ℚ) * ((m + 1).factorial : ℚ))

/-- A238390: `b k = (2k)! [x^(2k)] x/J₁(2x) = (2k)! [y^k] 1/E(y)`. -/
noncomputable def b (k : ℕ) : ℚ := ((2 * k).factorial : ℚ) * coeff k E⁻¹

/-- Schulte's conjecture (1). -/
theorem main : ∀ n : ℕ,
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (T n k : ℚ) * b k = if n = 0 then 1 else 0 := by
  sorry

end OMA.S_oeis_a280580
