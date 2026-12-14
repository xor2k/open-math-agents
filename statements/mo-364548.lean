import Mathlib

namespace OMA.S_mo_364548

open scoped Kronecker
noncomputable section

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

-- In an oriented orthonormal coframe of dimension 2m, the complex spinor
-- space has dimension 2^m and Clifford multiplication squares to minus one.
structure SpinAction (m : ℕ) where
  c : Fin (2 * m) → Mat (2 ^ m)
  sq : ∀ i, c i * c i = -1
  anti : ∀ i j, i ≠ j → c i * c j = -(c j * c i)

variable {m : ℕ}

def word (s : SpinAction m) (J : Finset (Fin (2 * m))) : Mat (2 ^ m) :=
  ((J.sort (· ≤ ·)).map s.c).prod

def chirality (s : SpinAction m) : Mat (2 ^ m) :=
  Complex.I ^ m • word s Finset.univ

-- The symbol sends each ordered Clifford monomial to the corresponding wedge.
-- Berezin integration extracts the coefficient of the oriented volume form.
abbrev SymbolCoeffs (m : ℕ) := Finset (Fin (2 * m)) → ℂ

def berezin (a : SymbolCoeffs m) : ℂ := a Finset.univ

def spinActionOf (s : SpinAction m) (a : SymbolCoeffs m) : Mat (2 ^ m) :=
  ∑ J, a J • word s J

def supertrace {ι : Type} [Fintype ι] [DecidableEq ι]
    (grading op : Matrix ι ι ℂ) : ℂ :=
  Matrix.trace (grading * op)

-- The pointwise supertrace identity on the graded tensor product S ⊗ W.
-- The odd part of b acts with the spinor grading sign.
-- The relative supertrace is the supertrace on the twisting space W.
theorem main : ∀ (m d : ℕ) (s : SpinAction m) (g : Mat d), g * g = 1 →
    ∀ (a : SymbolCoeffs m) (b : Mat d),
      let γ := chirality s
      let A := spinActionOf s a
      let even := (2 : ℂ)⁻¹ • (b + g * b * g)
      let odd := (2 : ℂ)⁻¹ • (b - g * b * g)
      supertrace (γ ⊗ₖ g) ((A ⊗ₖ even) + ((A * γ) ⊗ₖ odd)) =
        (-2 * Complex.I) ^ m * berezin a * supertrace g b := by sorry

end

end OMA.S_mo_364548
