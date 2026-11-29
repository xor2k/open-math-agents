import Mathlib

/-!
# Two algebraically independent irrational numbers alpha, beta s.t. alpha^beta is a rational number

Source: https://mathoverflow.net/questions/472302
Credit: @xor2k

The question text was taken from the catalogue copy of the post (the cached full text was not
available); the post consists of the one posing sentence below, which is fully visible there.

The question (Ali Taghavi, MathOverflow 472302, 30 May 2024) reads:
  Are there two algebraically independent irrational numbers alpha, beta s.t. alpha^beta is a
  rational number?

What is stated: the positive claim, i.e. there are real numbers alpha > 0 and beta, both
irrational, algebraically independent over Q, such that alpha^beta is rational.

Reading choices:
* The numbers are real, and alpha^beta is the real power `Real.rpow` with a positive base
  alpha, where it has its usual meaning exp(beta log alpha). Requiring alpha > 0 only makes
  the existence claim stronger; the same pair also answers a complex reading (for a positive
  base the principal complex power agrees with the real one).
* Algebraically independent over Q: `AlgebraicIndependent ℚ ![α, β]`, i.e. no nonzero
  polynomial P in Q[X, Y] has P(alpha, beta) = 0. In particular alpha is not equal to beta.
* Irrational is Mathlib's `Irrational` (not a rational number); it is stated separately as in
  the question, although it follows from algebraic independence.
* Rational: alpha^beta equals the image of some q in Q.

Disclosure: the answers on the page were not available offline (catalogue copy only), so it is
not known here whether an answer already settles it.
-/

namespace OMA.S_mo_472302

/-- The claim asked: there are algebraically independent irrational alpha, beta with
alpha^beta rational. -/
theorem main : ∃ α β : ℝ, 0 < α ∧ Irrational α ∧ Irrational β ∧
    AlgebraicIndependent ℚ ![α, β] ∧ ∃ q : ℚ, α ^ β = (q : ℝ) := by
  sorry

end OMA.S_mo_472302
