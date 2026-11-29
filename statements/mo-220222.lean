import Mathlib

/-!
# Doubt concerning a sum involving Kummer extension degrees

Source: https://mathoverflow.net/questions/220222
Credit: @xor2k

The post asks (TeX as in the post):

'Is it correct what follows?
sum_{n leq x} 1/k_n leq 2h sum_{n leq x} 1/(n varphi(n)) ll (log x)/x ,
by Abel's summation formula.'

Here `k_n` is the degree of the Kummer extension `Q(zeta_n, a^(1/n))` over `Q`, and
`varphi` is Euler's totient function. The first inequality of the chain follows from the
formula for `k_n` quoted in the post. `main` states the final step of the chain, the
asymptotic bound for the sum of `1/(n varphi(n))`; the chain is correct only if this
step holds.

Reading choices.
* `x` is real and the sum runs over the integers `1 ≤ n ≤ x`, i.e. `n` in `Icc 1 ⌊x⌋₊`.
* `f(x) ll g(x)` as `x` tends to infinity is read in its weakest form: there are real
  constants `C` and `x0` such that `f(x) ≤ C * g(x)` for every real `x ≥ x0`. No sign
  condition is put on `C`, and absolute values are not needed since both sides are
  positive for `x > 1`. Every usual reading (a bound for all `x ≥ 2`, a positive `C`,
  absolute values, big O at infinity) implies this one.
* The terms are `1 / (n * φ n)` in the reals, with Mathlib's `Nat.totient`.
* The later questions of the post (rational `a`, the analogue of Hooley's formula,
  literature) are not stated here.

Disclosure: the only answer on the page (answer 220237, not accepted) affirms the chain.
The dump of the page ends April 2024; later answers were not available.
-/

namespace OMA.S_mo_220222

/-- The sum of `1 / (n φ(n))` over the integers `1 ≤ n ≤ x`. -/
noncomputable def S (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / ((n : ℝ) * (Nat.totient n : ℝ))

/-- The claimed bound: `S(x) ll (log x) / x` as `x` tends to infinity. -/
theorem main : ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → S x ≤ C * (Real.log x / x) := by
  sorry

end OMA.S_mo_220222
