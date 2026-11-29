import Mathlib

/-!
# Asymptotics of system of linear equations

Source: https://mathoverflow.net/questions/119182
Credit: @xor2k

The question (majid, MathOverflow 119182, 17 January 2013) reads:
  I have a system of equations as follows.
  $$M(p) = 1+\frac{n-p-1}{n}M(n-1) + \frac{2}{n} N(p-1) + \frac{p-1}{n}M(p-1)$$
  $$N(p) = 1+\frac{n-p-1}{n}M(n-1) + \frac{p}{n}N(p-1)$$
  $$M(1) = 1+\frac{n-2}{n}M(n-1) + \frac{2}{n}N(0)$$
  $$N(0) = 1+\frac{n-1}{n}M(n-1)$$
  $M(p)$ is defined for $1 \leq p \leq n-1$.  $N(p)$ is defined for $0 \leq p \leq n-2$.
  Is it possible to work out what $M(n-1)$ is even approximately? I am interested in large
  $n$ solutions. [...]
  In fact by solving instances as large as $n =1000000$ it appears the value of $M(n-1)$ is
  $\Theta(n^{3/2})$. Does anyone have any idea how to attempt to prove this?

What is stated: the claim the question asks to prove, `M(n-1) = Theta(n^(3/2))`, in the form
of explicit two-sided bounds: there are constants `0 < c1` and `0 < c2` such that for every
`n >= 2` the system has a solution, and every solution satisfies
`c1 * n^(3/2) <= M(n-1) <= c2 * n^(3/2)`.

Reading choices:
* The target is the Theta claim of the last paragraph. The earlier sentence 'Is it possible
  to work out what M(n-1) is even approximately?' is not a precise claim and is not stated;
  no asymptotic constant and no closed form is claimed here.
* Ranges of the equations: the first equation is imposed for `2 <= p <= n-1` (for `p = 1` the
  post gives the separate third equation, and `M(0)` is not defined), the second for
  `1 <= p <= n-2` (for `p = 0` the post gives the separate fourth equation). These are exactly
  the indices for which all terms are among the unknowns `M(1..n-1)`, `N(0..n-2)`.
* The unknowns are real numbers, given as functions `M N : ℕ → ℝ`; only the values
  `M 1, ..., M (n-1)` and `N 0, ..., N (n-2)` occur in the equations, the other values are
  irrelevant. `n >= 2` is needed for `M(n-1)` to be one of the unknowns.
* Theta is stated uniformly for all `n >= 2` (not only for large `n`), together with the
  existence of a solution for every `n >= 2`, so that the bound is not vacuous; the bound is
  claimed for every solution (the solution is in fact unique on the relevant indices).
* `n^(3/2)` is the real power `(n : ℝ) ^ (3 / 2 : ℝ)`.

Numeric check of the formal system (exact rational arithmetic): `n = 2` gives `M(1) = 4` and
`n = 3` gives `M(2) = 33/5`, as in the examples of the post; `n = 4` gives `M(3) = 180/19`;
`M(n-1) / n^(3/2)` is about `0.98, 0.74, 0.66` for `n = 10, 100, 1000`.

Disclosure: there is no answer on the source page.
-/

namespace OMA.S_mo_119182

/-- `M, N` solve the system of the question for the given `n`. -/
def IsSolution (n : ℕ) (M N : ℕ → ℝ) : Prop :=
  (∀ p : ℕ, 2 ≤ p → p ≤ n - 1 →
      M p = 1 + ((n : ℝ) - p - 1) / n * M (n - 1) + 2 / (n : ℝ) * N (p - 1)
        + ((p : ℝ) - 1) / n * M (p - 1)) ∧
  (∀ p : ℕ, 1 ≤ p → p ≤ n - 2 →
      N p = 1 + ((n : ℝ) - p - 1) / n * M (n - 1) + (p : ℝ) / n * N (p - 1)) ∧
  M 1 = 1 + ((n : ℝ) - 2) / n * M (n - 1) + 2 / (n : ℝ) * N 0 ∧
  N 0 = 1 + ((n : ℝ) - 1) / n * M (n - 1)

/-- `M(n-1) = Theta(n^(3/2))`: for every `n >= 2` the system is solvable and every solution
has `M(n-1)` between two fixed positive multiples of `n^(3/2)`. -/
theorem main :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ n : ℕ, 2 ≤ n →
      (∃ M N : ℕ → ℝ, IsSolution n M N) ∧
      ∀ M N : ℕ → ℝ, IsSolution n M N →
        c1 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ M (n - 1) ∧ M (n - 1) ≤ c2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  sorry

end OMA.S_mo_119182
