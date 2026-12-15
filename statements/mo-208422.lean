import Mathlib

namespace OMA.S_mo_208422

open AlgebraicGeometry CategoryTheory

universe u

/-- Quasi-coherence as a property of sheaves of modules on X. -/
abbrev quasiCoherent (X : Scheme.{u}) :
    ObjectProperty (SheafOfModules.{u} X.ringCatSheaf) :=
  SheafOfModules.isQuasicoherent X.ringCatSheaf

/-- Global sections restricted to the full subcategory of quasi-coherent modules. -/
def globalSections (X : Scheme.{u}) :
    (quasiCoherent X).FullSubcategory ⥤ ModuleCat.{u} Γ(X, ⊤) :=
  (quasiCoherent X).ι ⋙ SheafOfModules.evaluation X.ringCatSheaf (.op ⊤)

/-- Since global sections is the right adjoint of the associated sheaf functor,
it is an equivalence precisely when both the unit and counit are isomorphisms. -/
theorem main :
    ∀ (X : Scheme.{u}), (globalSections X).IsEquivalence → IsAffine X := by sorry

end OMA.S_mo_208422
