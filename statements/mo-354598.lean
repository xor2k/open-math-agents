import Mathlib

/-!
# Cubic extensions of number fields and their local nature

Source: https://mathoverflow.net/questions/354598
Credit: @xor2k

The question, quoted from the post:

'Let F be an irreducible squarefree cubic polynomial over a number field K. Let L := K[x]/(F(x))
be a cubic extension of K. Suppose that alpha in L^x such that N_{L/K}(alpha) = beta^2 for some
beta in K^x, where N_{L/K} is the norm map of the field extension. Let v be a finite place of K,
and let {w_1, ..., w_n} be the set of all places of L dividing v (1 <= n <= 3). Let
L_v := K_v[x]/(F(x)) be a K_v-algebra. Then we have L_v = L_{w_1} x ... x L_{w_n}. Let
(alpha_1, ..., alpha_n) be the image of alpha in L^x -> L_v = L_{w_1} x ... x L_{w_n}.
Here is my question: Can we always have val_{w_i}(alpha_i) in 2Z for all 1 <= i <= n?
[the case of F irreducible over K_v is proved in the post] My question is that whether the above
statement is true when n = 2 or 3.'

The claim asked about is the universal one ('always'): in this situation every val_{w_i}(alpha_i)
is even. It is stated here as `main` (a positive claim; the expected answer is that it fails).

Reading choices:
* A cubic extension L = K[x]/(F) with F irreducible of degree 3 is, up to isomorphism over K, the
  same thing as a number field L with a K-algebra structure and [L : K] = 3 (primitive element
  theorem); `main` quantifies over such pairs K, L (in `Type`).
* alpha in L^x and beta in K^x are nonzero elements with `Algebra.norm K alpha = beta ^ 2`.
* The finite places w of L are the nonzero prime ideals of the ring of integers of L
  (`IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)`). Every finite place of L
  divides exactly one finite place v of K, so quantifying over all v and all w_i dividing v is
  the same as quantifying over all w; the number n of places above v is not restricted (the case
  n = 1 is included; it is the case proved in the post when F is irreducible over K_v).
* alpha_i is the image of alpha in the completion L_{w_i}, and val_{w_i} is the normalized
  valuation (value group Z), so val_{w_i}(alpha_i) is the w_i-adic valuation of alpha in L. In
  Mathlib this is `w.valuation L alpha`, which takes values in the multiplicative copy of Z with
  zero and equals `WithZero.exp (-ord_w(alpha))`; evenness of ord_w(alpha) is stated as
  `w.valuation L alpha = WithZero.exp (2 * k)` for some integer k.

Disclosure: the dump of the page used here (April 2024) contains no answers at all, accepted or
not; later answers were not available. The claim fails, e.g. for K = Q, L = Q(2^(1/3)),
alpha = 1 + 2t - t^2 with t^3 = 2, of norm 25, at the prime of residue degree 2 above 5
(checked with PARI: the valuations of alpha at the two primes above 5 are 0 and 1).
-/

namespace OMA.S_mo_354598

open IsDedekindDomain NumberField

/-- For a cubic extension L / K of number fields and a nonzero alpha in L whose norm to K is a
square, the valuation of alpha at every finite place of L is even. -/
theorem main :
    ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
      Module.finrank K L = 3 →
      ∀ (α : L) (β : K), α ≠ 0 → β ≠ 0 → Algebra.norm K α = β ^ 2 →
        ∀ w : HeightOneSpectrum (𝓞 L), ∃ k : ℤ, w.valuation L α = WithZero.exp (2 * k) := by
  sorry

end OMA.S_mo_354598
