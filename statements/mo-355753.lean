import Mathlib

namespace OMA.S_mo_355753

open WeierstrassCurve
open scoped Classical

variable {k : Type*} [Field k] (E : Affine k)

-- The point at infinity is the identity. The pole order there of a nonzero
-- affine function is the degree of its norm down to the x-line.
def regular (p : E.Point) (f : E.FunctionField) : Prop :=
  ∃ a b : E.CoordinateRing, b ≠ 0 ∧
    f = algebraMap E.CoordinateRing E.FunctionField a /
        algebraMap E.CoordinateRing E.FunctionField b ∧
    match p with
    | .zero => (Algebra.norm (Polynomial k) a).degree ≤ (Algebra.norm (Polynomial k) b).degree
    | .some x y _ => b ∉ Affine.CoordinateRing.XYIdeal E x (Polynomial.C y)

-- Stalk of O(nA) inside the function field, using the maximal ideal at A.
def line (A : E.Point) (n : ℕ) (p : E.Point) (f : E.FunctionField) : Prop :=
  if p = A then
    ∀ t : E.FunctionField, regular E p t → (t = 0 ∨ ¬ regular E p t⁻¹) →
      regular E p (t ^ n * f)
  else regular E p f

-- In a rational basis of the quotient, the columns generate its stalk at p.
def sectionAt (q : Matrix (Fin 3) (Fin 6) E.FunctionField) (p : E.Point)
    (v : Fin 3 → E.FunctionField) : Prop :=
  ∃ x : Fin 6 → E.FunctionField, (∀ i, regular E p (x i)) ∧ q.mulVec x = v

def lagrangianQuotient (q : Matrix (Fin 3) (Fin 6) E.FunctionField) : Prop :=
  Function.Surjective q.mulVec ∧
  ∀ x y : Fin 6 → E.FunctionField, q.mulVec x = 0 → q.mulVec y = 0 →
    ∑ i : Fin 3, (x (Fin.castAdd 3 i) * y (Fin.natAdd 3 i) -
      y (Fin.castAdd 3 i) * x (Fin.natAdd 3 i)) = 0

-- A rational trivialization identifies the determinant stalks with O(6P).
def determinantCondition (q : Matrix (Fin 3) (Fin 6) E.FunctionField) : Prop :=
  ∃ c : E.FunctionField, c ≠ 0 ∧ ∀ (p : E.Point) (f : E.FunctionField),
    line E .zero 6 p f ↔
      ∃ M : Matrix (Fin 3) (Fin 3) E.FunctionField,
        (∀ i, sectionAt E q p (M i)) ∧ c * M.det = f

-- One rational change of basis must identify the lattices at every point.
def splits (q : Matrix (Fin 3) (Fin 6) E.FunctionField) : Prop :=
  ∃ A : Fin 3 → E.Point, (∑ i, A i) = 0 ∧
    ∃ T : (Fin 3 → E.FunctionField) ≃ₗ[E.FunctionField] (Fin 3 → E.FunctionField),
      ∀ p v, sectionAt E q p v ↔ ∀ i, line E (A i) 2 p (T v i)

theorem main : ∀ (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (W : Affine K) [W.IsElliptic],
    ¬ ∀ q : Matrix (Fin 3) (Fin 6) W.FunctionField,
      lagrangianQuotient W q → determinantCondition W q → splits W q := by sorry

end OMA.S_mo_355753
