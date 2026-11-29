import Mathlib

/-!
# Banach Algebras and the peripheral spectrum

Source: https://mathoverflow.net/questions/105627
Credit: @xor2k

The post states a 'little theorem' that the asker is trying to prove:

'Denote by psp(a) the peripheral spectrum of a in A.
Theorem. Let A be a Banach algebra with a in A, r(A)>0 and
psp(a)={lambda_1,lambda_2,...,lambda_k}. Then a = a_0 + sum_1^k lambda_i p_i
where a_0=a(1-p) and p is the spectral projection relative to a and
{lambda_1,lambda_2,...,lambda_k}.'

and in the attempted proof: 'we have that
p=p(lambda_1,a)+p(lambda_2,a)+...+p(lambda_k,a)=p_1+p_2+...+p_k
(if we denote p(lambda_i,a) by p_i).'

`main` is the theorem as claimed, for every unital complex Banach algebra.

Reading choices.
* A Banach algebra is a complete normed unital algebra over the complex numbers
  (`NormedRing`, `NormedAlgebra ℂ`, `CompleteSpace`); a unit is needed for `1 - p`.
* 'r(A)>0' is read as: the spectral radius of `a` is positive.
* The peripheral spectrum of `a` is the set of spectral values of modulus equal to the
  spectral radius. The hypothesis says that it is the finite set `Λ` (so the `lambda_i`
  are distinct, and they are isolated points of the spectrum or the hypothesis on `ε`
  below cannot be met).
* The spectral projection `p(lambda, a)` is the Riesz contour integral
  `(2 pi i)^(-1) ∮ (z - a)^(-1) dz` over a circle centred at `lambda` of radius `ε lambda > 0`
  such that the closed disc meets the spectrum only in `lambda` (the value does not depend
  on the admissible radius). `resolvent a z` is Mathlib's `(z • 1 - a)⁻¹`.
* `p` is the sum of the `p_i`, as the post itself says. (In the classical definition `p` is
  one contour integral around the whole set; this agrees with the sum by Cauchy's theorem,
  and for a one-point peripheral spectrum the two are literally the same.)

No answer was posted in the available dump of the page (it ends April 2024; nothing was
accepted, and later answers were not available), so nothing on the page settles the claim.
-/

namespace OMA.S_mo_105627

open scoped ENNReal NNReal Real

/-- The peripheral spectrum: spectral values whose modulus is the spectral radius. -/
def peripheralSpectrum {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (a : A) : Set ℂ :=
  {z | z ∈ spectrum ℂ a ∧ ((‖z‖₊ : ℝ≥0) : ℝ≥0∞) = spectralRadius ℂ a}

/-- The Riesz contour integral of the resolvent of `a` over the circle of centre `c`, radius `r`. -/
noncomputable def rieszProjection {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (a : A) (c : ℂ) (r : ℝ) : A :=
  (2 * (π : ℂ) * Complex.I)⁻¹ • ∮ z in C(c, r), resolvent a z

/-- The claimed theorem: `a = a (1 - p) + ∑ lambda_i p_i` with `p = ∑ p_i`. -/
theorem main :
    ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
      (a : A) (Λ : Finset ℂ) (ε : ℂ → ℝ),
      0 < spectralRadius ℂ a →
      peripheralSpectrum a = (Λ : Set ℂ) →
      (∀ c ∈ Λ, 0 < ε c ∧ Metric.closedBall c (ε c) ∩ spectrum ℂ a = {c}) →
      a = a * (1 - ∑ c ∈ Λ, rieszProjection a c (ε c))
            + ∑ c ∈ Λ, c • rieszProjection a c (ε c) := by
  sorry

end OMA.S_mo_105627
