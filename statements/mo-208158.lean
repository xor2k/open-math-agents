import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Isotropic ternary forms

Source: https://mathoverflow.net/questions/208158
Credit: @xor2k

The posing sentences:

'In page 303 it is said that given any other general integral isotropic form f(X), there is
an integer m not equal to 0 and a nonsingular 3 x 3 integral matrix M such that
m f(X) = f_0(MX).'
'For example, the ternary form f(X)=19x^2+5y^2-z^2 is isotropic since 19+45=64 and 76+5=81
(...). What is M for this particular ternary form?'

Here f_0(X) = xz - y^2 with X = (x, y, z), as defined in the question.

Reading choices:
* The question asks for M for the one explicit form f(X) = 19x^2 + 5y^2 - z^2. It is stated
  as the existence claim of the quoted sentence for this f: there are an integer m with
  m not equal to 0 and a 3 x 3 integer matrix M with nonzero determinant (nonsingular) such
  that m f(X) = f_0(M X) for every integer column vector X. An explicit M is the witness
  given in the proof file.
* X ranges over integer vectors; since both sides are integer quadratic forms in X, this is
  the same as the polynomial identity (and as the identity over the rationals).
* The general question (how to compute M for every isotropic form) is not a precise claim
  and is not stated.

Disclosure: answer 208394 on the page (not accepted; author name not in our copy) gives
such a matrix, N^T H N = -95 G, which is the witness m = -95 used in the proof. The answers were not accepted, and later answers (after April 2024) were
not available.
-/

namespace OMA.S_mo_208158

/-- The form f_0(x, y, z) = x z - y^2. -/
def f0 (X : Fin 3 → ℤ) : ℤ := X 0 * X 2 - X 1 ^ 2

/-- The form f(x, y, z) = 19 x^2 + 5 y^2 - z^2. -/
def f (X : Fin 3 → ℤ) : ℤ := 19 * X 0 ^ 2 + 5 * X 1 ^ 2 - X 2 ^ 2

/-- There are an integer m not equal to 0 and a nonsingular integer 3 x 3 matrix M with
m f(X) = f_0(M X) for all integer vectors X. -/
theorem main :
    ∃ (m : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ),
      m ≠ 0 ∧ M.det ≠ 0 ∧ ∀ X : Fin 3 → ℤ, m * f X = f0 (M.mulVec X) := by
  sorry

end OMA.S_mo_208158
