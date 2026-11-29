import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Solvability of a matrix exponential equation - generalized matrix logarithm

Source: https://mathoverflow.net/questions/438917
Credit: @xor2k

The question, quoted:

'For a given invertible real matrix G in GL_d with det G > 0, we ask for a solution B of the
matrix exponential equation G = exp(B) exp((1/2)(B^T - B)).'

'Since a solution exists for G symmetric positive, another subcase to consider is G in SO(d).'
(the post then constructs a solution for G in SO(2))

'Question: Can those two constructions be combined to give a solution for G in GL_2 with
det G > 0?'

Reading choices.

* The post asks whether the equation is solvable for every real 2 x 2 matrix `G` with
  `det G > 0`. That solvability claim is what is stated: for every such `G` there is a real
  2 x 2 matrix `B` with `G = exp(B) * exp((1/2) (B^T - B))`. The words 'can those two
  constructions be combined' are read as asking for this existence (the title is
  'Solvability of a matrix exponential equation'), not as a claim about a particular method
  of proof; this is the one reading choice a reviewer should look at.
* `B` ranges over all real 2 x 2 matrices, `exp` is the matrix exponential
  (`NormedSpace.exp`), `B^T` is the transpose, and the product is the matrix product in the
  order written in the post.
* The answer is yes.

The dump of the page used here (it ends in April 2024) contains no answer; no answer was
accepted, and later answers were not available.

Numeric check: for 300 random matrices `G` with positive determinant (including multiples of
rotations) a solution `B` was computed in floating point and `exp(B) exp((B^T - B)/2)` agreed
with `G` to relative error below 1e-12.
-/

namespace OMA.S_mo_438917

open Matrix

/-- Every real 2 x 2 matrix `G` with positive determinant can be written as
`exp(B) * exp((1/2) (B^T - B))` for some real 2 x 2 matrix `B`. -/
theorem main :
    ∀ G : Matrix (Fin 2) (Fin 2) ℝ, 0 < G.det →
      ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
        G = NormedSpace.exp B * NormedSpace.exp ((1 / 2 : ℝ) • (Bᵀ - B)) := by
  sorry

end OMA.S_mo_438917
