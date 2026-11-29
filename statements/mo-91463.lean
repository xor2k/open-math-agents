import Mathlib

/-!
# Identifying a system of ODEs: the interior points collide in finite time

Source: https://mathoverflow.net/questions/91463
Credit: @xor2k

The post: 'let x_j = x_j(t), j = 1, ..., 4, be real values dependent on time t, all distinct at
t = 0, and satisfying the system
  d x_j / dt = m_j / q'(x_j) = m_j prod_{k ≠ j} (x_j - x_k)^(-1),  j = 1, ..., 4,
where q(x) = prod_{j=1}^4 (x - x_j) and q'(x) is its derivative with respect to x. Here m_j are
positive numbers.'
Question 2 of the post: 'I needed to prove the fact that the interior x_j's collide in a finite
time. Does this follow from any general fact in dynamical systems or systems of ODEs?'

Only the precise claim inside question 2 is stated here (the interior points collide in a finite
time). Question 1 (a name for the system) and question 3 (general n, rational right hand sides)
are not precise claims and are left out; the part 'does this follow from any general fact' is not
formalized either.

Reading choices.
* The four points are labelled in increasing order, `x 0 < x 1 < x 2 < x 3` (indices `Fin 4`
  instead of 1, ..., 4). The system is invariant under relabelling, so this loses nothing; the
  interior points are `x 1` and `x 2`.
* 'Collide in a finite time' is read as: the ordered configuration cannot persist for all times
  `t ≥ 0`. Formally: there are no functions `x j` that satisfy the system at every `t ≥ 0` and
  stay strictly ordered at every `t ≥ 0`. (As long as the points are distinct the right hand side
  is defined and the order cannot change; the two outer gaps `x 1 - x 0` and `x 3 - x 2` only
  grow, and no point escapes to infinity in finite time, so the only way for the solution to stop
  is that the inner gap `x 2 - x 1` reaches `0`. That last step, the identification of the
  breakdown with a collision of the two interior points, is standard ODE continuation and is
  not part of the formal claim.)
* The derivative is the one-sided derivative within `[0, ∞)` (`HasDerivWithinAt` on `Set.Ici 0`),
  which at `t > 0` is the ordinary derivative and at `t = 0` the right derivative; the functions
  are total functions `ℝ → ℝ` whose values at negative times are irrelevant.
* The weights `m j` are arbitrary positive reals.

Disclosure: the answer 95511 on the page (score 1; the offline dump does not record
the author) gives a comparison argument for this claim. The
source used is an offline dump that ends in April 2024; none of the answers there was accepted,
and later answers were not available.

Numeric check: 8 random initial positions and weights, integrated with scipy LSODA; the inner
gap dropped to 1e-4 at a finite time in every case (times 7.4e-5 to 3.72).
-/

namespace OMA.S_mo_91463

theorem main : ∀ m : Fin 4 → ℝ, (∀ j, 0 < m j) →
    ¬ ∃ x : Fin 4 → ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → x 0 t < x 1 t ∧ x 1 t < x 2 t ∧ x 2 t < x 3 t) ∧
      (∀ j : Fin 4, ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (x j)
          (m j * ∏ k ∈ Finset.univ.erase j, (x j t - x k t)⁻¹) (Set.Ici 0) t) := by
  sorry

end OMA.S_mo_91463
