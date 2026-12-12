import Mathlib

namespace OMA.S_mo_159657

open IsLocalRing

def IsBlock {A : Type*} [Ring A] (b : A) : Prop :=
  b ≠ 0 ∧ b * b = b ∧ (∀ x, b * x = x * b) ∧
    ∀ e : A, e * e = e → (∀ x, e * x = x * e) → e * b = e → e = 0 ∨ e = b

def HasDefect {O G : Type*} [CommRing O] [IsLocalRing O] [Group G] [Finite G]
    (b : MonoidAlgebra O G) (p d : ℕ) : Prop :=
  IsGreatest {n : ℕ | ∃ P : Subgroup G, Nat.card P = p ^ n ∧
    ∃ g : G, (∀ x : P, (x : G) * g = g * x) ∧ b.coeff g ∉ maximalIdeal O} d

def IsKnoerr {O G M : Type*} [CommRing O] [Group G] [AddCommGroup M]
    [Module O M] [Module.Finite O M] [Module.Free O M]
    [Module (MonoidAlgebra O G) M] [IsScalarTower O (MonoidAlgebra O G) M] : Prop :=
  let tr := fun f : Module.End (MonoidAlgebra O G) M =>
    LinearMap.trace O M (f.restrictScalars O)
  Ideal.span (tr '' {f | ¬ IsUnit f}) < Ideal.span (tr '' {f | IsUnit f})

def ExactPower (p k n : ℕ) : Prop :=
  p ^ k ∣ n ∧ ¬ p ^ (k + 1) ∣ n

theorem main :
    ∀ (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [IsAdicComplete (maximalIdeal O) O]
      (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p]
      (G : Type*) [Group G] [Finite G]
      (M : Type*) [AddCommGroup M] [Module O M] [Module.Finite O M] [Module.Free O M]
      [Module (MonoidAlgebra O G) M] [IsScalarTower O (MonoidAlgebra O G) M]
      (b : MonoidAlgebra O G) (a d h : ℕ),
      2 ≤ d → IsBlock b → HasDefect b p d → (∀ m : M, b • m = m) →
      IsKnoerr (O := O) (G := G) (M := M) →
      ExactPower p a (Nat.card G) →
      ExactPower p (a - d + h) (Module.finrank O M) →
      h + 2 ≤ d := by sorry

end OMA.S_mo_159657
