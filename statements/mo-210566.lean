import Mathlib

namespace OMA.S_mo_210566

open MvPolynomial
open scoped Classical

variable {K : Type} [Field K] {n : ℕ}

-- Nontrivial irreducible affine cones represent integral projective subvarieties.
def Cone (K : Type) [Field K] (n : ℕ) :=
  { V : Set (Fin n → K) //
    (∃ x ∈ V, x ≠ 0) ∧
    (∀ a : K, ∀ x ∈ V, a • x ∈ V) ∧
    zeroLocus K (vanishingIdeal K V) = V ∧
    (vanishingIdeal K V).IsPrime }

noncomputable def equations (V : Cone K n) : Ideal (MvPolynomial (Fin n) K) :=
  vanishingIdeal K V.val

noncomputable def tangent (V : Cone K n) (x : Fin n → K) :
    Submodule K (Fin n → K) :=
  ⨅ f : equations V, LinearMap.ker
    (∑ i : Fin n, eval x (pderiv i f.val) •
      (LinearMap.proj i : (Fin n → K) →ₗ[K] K))

def smoothAt (V : Cone K n) (x : Fin n → K) : Prop :=
  Module.finrank K (tangent V x) + (equations V).height.toNat = n

def transverse (X V B : Cone K n) : Prop :=
  ∀ x ∈ V.val ∩ B.val, x ≠ 0 →
    smoothAt V x ∧ smoothAt B x ∧ tangent V x ⊔ tangent B x = tangent X x

-- Length at the generic point of a prime divisor of W.
noncomputable def multiplicity (W V : Cone K n) (f : MvPolynomial (Fin n) K) : ℤ :=
  letI : (equations V).IsPrime := V.property.2.2.2
  let R := Localization.AtPrime (equations V)
  (Module.length R (R ⧸ (equations W ⊔ Ideal.span {f}).map
    (algebraMap (MvPolynomial (Fin n) K) R))).toNat

-- Every rational function on W is a quotient of forms of equal degree.
def principal (X : Cone K n) (c : Cone K n → ℤ) : Prop :=
  ∃ W : Cone K n, W.val ⊆ X.val ∧
    ∃ (d : ℕ) (f g : MvPolynomial (Fin n) K),
      f.IsHomogeneous d ∧ g.IsHomogeneous d ∧
      f ∉ equations W ∧ g ∉ equations W ∧
      ∀ V, c V = if V.val ⊆ W.val ∧ (equations V).height = (equations W).height + 1
        then multiplicity W V f - multiplicity W V g else 0

def movable (X A B : Cone K n) : Prop :=
  ∃ c : Cone K n → ℤ, (Function.support c).Finite ∧
    (∀ V, c V ≠ 0 → V.val ⊆ X.val ∧ (equations V).height = (equations A).height ∧
      transverse X V B) ∧
    c - Pi.single A 1 ∈ AddSubgroup.closure { z | principal X z }

-- The universal moving assertion is false for possibly singular B.
theorem main : ¬ ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (X A B : Cone K n),
    (∀ x ∈ X.val, x ≠ 0 → smoothAt X x) →
    A.val ⊆ X.val → B.val ⊆ X.val → movable X A B := by sorry

end OMA.S_mo_210566
