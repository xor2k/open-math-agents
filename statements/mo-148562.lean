import Mathlib

/-!
# trigonometric polynomial

Source: https://mathoverflow.net/questions/148562
Credit: @xor2k

The question (MathOverflow 148562, title 'trigonometric polynomial') reads:
  Can anyone tell me the following statement is true or not? Thank you.
  There are two polynomials:
  p(r,\theta) = \sin(n_0\theta) + \sum_{j=1}^{\ell} a_j r^{n_j} \sin(n_j\theta), \quad r>0
  \widetilde{p}(r,\theta) = \sin(n_0\theta)
      + \sum_{j=1}^{\ell} \widetilde{a}_j r^{\widetilde{n}_j} \sin(\widetilde{n}_j\theta), \quad r>0
  where $1\le n_0 < n_1 <\cdots<n_{\ell}$, $1\le n_0 < \widetilde{n}_1 <\cdots<\widetilde{n}_{\ell}$.
  $n_j,\ \widetilde{n}_j\in\mathbb{N}$, $a_{\ell}, \widetilde{a}_{\ell}>0$,
  $a_j\geq0$, $\widetilde{a}_j\geq0$, $j=1,\cdots,\ell-1$.
  If these two polynomials are different, then can there exists point $(r_0,\theta_0)$ such that
  $$ p(r_0,\theta_0)\cdot \widetilde{p}(r_0,\theta_0)<0. $$

What is stated: the statement the post asks about ('true or not'), as the positive claim: if
the two polynomials are different, then there is a point `(r_0, theta_0)` with `r_0 > 0` where
the product is negative.

Reading choices:
* The first term is `sin(n_0 theta)` without a power of `r`, exactly as written in the post
  (both displayed formulas agree on this).
* The indices `j = 1, ..., l` are modelled by `Fin l`. Both polynomials share `n_0` and `l`,
  as in the post. The top coefficient condition `a_l > 0` is stated for the index `j` with
  `j + 1 = l`; for `l = 0` both polynomials are `sin(n_0 theta)` and the claim is vacuous.
* `r` and `theta` are real, `r > 0` as in the post, `theta` is any real number.
* 'these two polynomials are different' is read as: they differ as functions, that is, at
  some point `(r, theta)` with `r > 0`. Since coefficients `a_j = 0` are allowed for `j < l`,
  two different lists of data can give the same function; then the product is a square and
  the claim would fail for a trivial reason, so difference of the data is not the reading
  used here.
* 'can there exists' is read as 'does there exist' (the statement to be judged true or not).

Not stated: the 'original problem' at the end of the post (an identity of two series from
which the exponents and the numbers lambda_k, sigma_k should be recovered); the post asks
about the statement above and gives the series problem as background only.

Disclosure: the dump of the page (which ends April 2024) contains no answer; there was no
accepted answer, and later answers were not available.

Numeric check: for 300 random instances (n_0 in 1..3, l in 1..3, random exponents and
coefficients, also with equal exponent lists) a grid search always found a point with
negative product.
-/

namespace OMA.S_mo_148562

/-- The polynomial `p(r, theta) = sin(n0 theta) + sum_j a_j r^(n_j) sin(n_j theta)`. -/
noncomputable def p (n0 l : ℕ) (n : Fin l → ℕ) (a : Fin l → ℝ) (r θ : ℝ) : ℝ :=
  Real.sin (n0 * θ) + ∑ j : Fin l, a j * r ^ n j * Real.sin (n j * θ)

/-- If the two polynomials are different, they have opposite signs at some point. -/
theorem main :
    ∀ (n0 l : ℕ) (n n' : Fin l → ℕ) (a a' : Fin l → ℝ),
      1 ≤ n0 →
      StrictMono n → (∀ j, n0 < n j) →
      StrictMono n' → (∀ j, n0 < n' j) →
      (∀ j, 0 ≤ a j) → (∀ j : Fin l, j.val + 1 = l → 0 < a j) →
      (∀ j, 0 ≤ a' j) → (∀ j : Fin l, j.val + 1 = l → 0 < a' j) →
      (∃ r θ : ℝ, 0 < r ∧ p n0 l n a r θ ≠ p n0 l n' a' r θ) →
      ∃ r θ : ℝ, 0 < r ∧ p n0 l n a r θ * p n0 l n' a' r θ < 0 := by
  sorry

end OMA.S_mo_148562
