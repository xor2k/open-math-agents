import Mathlib

/-!
# Bergman norm on a bigger domain

Source: https://mathoverflow.net/questions/232000
Credit: @xor2k

The question (MathOverflow 232000) reads, in part:
  Let $D$ be a unit disc [...]. Let $E$ be an open subset of $D$. Consider the functional on the
  space of all holomorphic functions on $D$ defined by $\|f\|^2_E=\int_{E}|f(z)|^{2}dA(z)$. I need
  to find out for which $E$ this norm defines a Banach space of holomorphic functions. I've
  reduced this problem to the following:
  does there exist a sequence $f_1,f_2,...$ of holomorphic functions on $D$ and a sequence of
  points $z_1,z_2,...$, converging in $D\backslash E$, such that $\|f\|_E\le 1$, but
  $|f_n(z_n)|\to\infty$?
  [...] For example, it would be interesting to consider $D\backslash E$ to be a horde in $D$,
  solid triangle with a vertex on $\partial D$ or a disc of a smaller radius touching
  $\partial D$. My guess is that the first two give rise to a Banach space, while the last one
  doesn't.

What is stated: the guess for the second example, in the form of the reduced question of the
asker: when D minus E is a solid triangle with a vertex on the unit circle, there is NO sequence
as in the reduced question. Only this part of the guess is stated; the chord case, the smaller
disc case and the general question for which E are not stated.

Reading choices:
* D is the open unit disc `Metric.ball 0 1` in ℂ and dA is Lebesgue measure (`volume` on ℂ).
* A solid triangle with a vertex on the boundary: the convex hull of three points a, b, c with
  |a| = 1, |b| < 1, |c| < 1, not collinear (the imaginary part of (b - a) times the conjugate
  of (c - a) is nonzero). Then E = D minus the triangle is open.
* The guess 'gives rise to a Banach space' is read through the asker's own reduction: no
  sequence exists.
* Holomorphic on D: `DifferentiableOn ℂ (f n) D`. The bound is the norm bound for every f_n,
  with the integral of |f_n|^2 over E taken as a lower Lebesgue integral of extended reals
  (so it is a genuine bound, also for functions that are not square integrable).
* Converging in D minus E: the points z_n lie in D minus E and converge to a point of D minus E.
-/

namespace OMA.S_mo_232000

/-- The open unit disc. -/
def D : Set ℂ := Metric.ball 0 1

/-- The squared norm of the question: the integral of `|f|^2` over `E`. -/
noncomputable def normSqOn (E : Set ℂ) (f : ℂ → ℂ) : ENNReal :=
  ∫⁻ z in E, ‖f z‖ₑ ^ 2

/-- The reduced question of the asker has a positive answer for `E`: there are holomorphic
functions on the disc with `‖f_n‖_E ≤ 1` and points converging in `D \ E` where `|f_n|` blows
up. -/
def BadSequenceExists (E : Set ℂ) : Prop :=
  ∃ f : ℕ → ℂ → ℂ, ∃ z : ℕ → ℂ, ∃ z₀ : ℂ,
    (∀ n, DifferentiableOn ℂ (f n) D) ∧ (∀ n, normSqOn E (f n) ≤ 1) ∧
    (∀ n, z n ∈ D \ E) ∧ z₀ ∈ D \ E ∧ Filter.Tendsto z Filter.atTop (nhds z₀) ∧
    Filter.Tendsto (fun n => ‖f n (z n)‖) Filter.atTop Filter.atTop

/-- The guess of the asker for a solid triangle with a vertex on the boundary circle. -/
theorem main : ∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → ‖c‖ < 1 →
    ((b - a) * (starRingEnd ℂ) (c - a)).im ≠ 0 →
    ¬ BadSequenceExists (D \ convexHull ℝ {a, b, c}) := by
  sorry

end OMA.S_mo_232000
