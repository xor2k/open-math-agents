import OMAStatements.S_mo_219510

open scoped TensorProduct
open CommRing OMA.S_mo_219510

namespace CartierHelper

private theorem represents (R : Type*) [CommRing R] [IsNoetherianRing R]
    (L : Pic R) : ∃ D : CartierDivisor R, associatedLineBundle R D = L := by
  have : IsNoetherianRing (FractionRing R) :=
    IsLocalization.isNoetherianRing (nonZeroDivisors R) _ inferInstance
  have : Finite (MaximalSpectrum (FractionRing R)) := inferInstance
  change L ∈ (Submodule.unitsToPic R (FractionRing R)).range
  rw [Submodule.range_unitsToPic, relPic_eq_top]
  exact Subgroup.mem_top _

end CartierHelper

theorem OMA.solution : type_of% @OMA.S_mo_219510.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _ _ _ L
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (A ⊗[k] B) :=
    Algebra.FiniteType.isNoetherianRing A (A ⊗[k] B)
  exact CartierHelper.represents _ L
