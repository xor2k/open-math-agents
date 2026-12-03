import OMAStatements.S_mo_506793
import Mathlib

open scoped Manifold ContDiff

namespace OMA.P506793

abbrev G4 := Multiplicative (ZMod 4)

instance : TopologicalSpace G4 := ⊥
instance : DiscreteTopology G4 := ⟨rfl⟩

noncomputable instance chartedG4 : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G4 :=
  ChartedSpace.ofDiscreteTopology

instance isManG4 : IsManifold (𝓡 0) ∞ G4 := IsManifold.of_discreteTopology _

noncomputable instance lieG4 : LieGroup (𝓡 0) ∞ G4 :=
  { (inferInstance : IsManifold (𝓡 0) ∞ G4) with
    contMDiff_mul := contMDiff_of_discreteTopology
    contMDiff_inv := contMDiff_of_discreteTopology }

/-- Klein four-group law transported to the underlying type of `G4`. -/
noncomputable def kleinEquiv : G4 ≃ (ZMod 2 × ZMod 2) :=
  Fintype.equivOfCardEq (by simp [ZMod.card])

noncomputable def kleinLaw :
    OMA.S_mo_506793.ContinuousFamilyOfGroupLaws (EuclideanSpace ℝ (Fin 0)) G4 where
  mul _ a b := kleinEquiv.symm (kleinEquiv a + kleinEquiv b)
  inv _ a := kleinEquiv.symm (-(kleinEquiv a))
  one _ := kleinEquiv.symm 0
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology
  continuous_one := continuous_of_discreteTopology
  mul_assoc := by intro x a b c; simp [add_assoc]
  one_mul := by intro x a; simp
  mul_one := by intro x a; simp
  mul_left_inv := by intro x a; simp

end OMA.P506793

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506793.main) := by
  intro H
  obtain ⟨h, _, _, hh⟩ := (H 0 0 OMA.P506793.G4 OMA.P506793.kleinLaw).2
  obtain ⟨_, _, hm⟩ := hh 0
  have h1 : h 0 (OMA.P506793.kleinLaw.one 0) = 1 := by
    have := hm (OMA.P506793.kleinLaw.one 0) (OMA.P506793.kleinLaw.one 0)
    rw [OMA.P506793.kleinLaw.mul_one] at this
    simpa using this
  obtain ⟨c, hc⟩ := (h 0).surjective (Multiplicative.ofAdd (1 : ZMod 4))
  have h2 : (h 0 (OMA.P506793.kleinLaw.mul 0 c c)) = 1 := by
    have : OMA.P506793.kleinLaw.mul 0 c c = OMA.P506793.kleinLaw.one 0 := by
      have hz : ∀ z : ZMod 2 × ZMod 2, z + z = 0 := by decide
      simp [OMA.P506793.kleinLaw, hz]
    rw [this, h1]
  rw [hm, hc] at h2
  revert h2
  decide
