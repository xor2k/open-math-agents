import Mathlib

namespace OMA.S_mo_55856

open CongruenceSubgroup Filter

noncomputable section

/-- Kill stabilizers of points of the upper half-plane and of cusps,
then abelianize and reduce modulo p. -/
def relations (N p : ℕ) : Subgroup (Gamma0 N) :=
  Subgroup.normalClosure {g |
    |g.val 0 0 + g.val 1 1| ≤ 2 ∨
    (∃ a b : Gamma0 N, g = a * b * a⁻¹ * b⁻¹) ∨
    (∃ a : Gamma0 N, g = a ^ p)}

instance (N p : ℕ) : (relations N p).Normal :=
  Subgroup.normalClosure_normal

/-- Multiplicative presentation of H₁ of the compact curve X₀(N) over 𝔽ₚ. -/
abbrev H1 (N p : ℕ) := (Gamma0 N) ⧸ relations N p

/-- For i coprime to D and D coprime to N, choose a matrix taking 0 to i/D.
Other i have character value zero. -/
def liftCusp (N D i : ℕ) : Gamma0 N :=
  Classical.epsilon fun g : Gamma0 N => g.val 0 1 = (i : ℤ) ∧ g.val 1 1 = (D : ℤ)

/-- Subtract {0, ∞} from each path since the character sums to zero.
The resulting loop {i/D, 0} represents the inverse of the chosen matrix. -/
def special (N p D : ℕ) (χ : DirichletCharacter ℤ D) : H1 N p :=
  ((List.range D).map fun i =>
    (QuotientGroup.mk (liftCusp N D i) : H1 N p) ^ (-(χ (i : ZMod D)))).prod

/-- Primitive nontrivial quadratic characters ordered by absolute discriminant. -/
def family (N B : ℕ) :=
  {x : Σ D : ℕ, DirichletCharacter ℤ D //
    1 < x.1 ∧ x.1 ≤ B ∧ Nat.Coprime x.1 N ∧
    x.2.IsPrimitive ∧ x.2.IsQuadratic ∧ x.2 ≠ 1}

theorem main : ∀ (N p : ℕ), 0 < N → p.Prime → ∀ a : H1 N p,
    Tendsto (fun B : ℕ =>
      (Nat.card {x : family N B // special N p x.val.1 x.val.2 = a} : ℝ) /
        (Nat.card (family N B) : ℝ))
      atTop (nhds (1 / (Nat.card (H1 N p) : ℝ))) := by sorry

end

end OMA.S_mo_55856
