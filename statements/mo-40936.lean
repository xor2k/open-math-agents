import Mathlib

namespace OMA.S_mo_40936

open CategoryTheory AlgebraicTopology

/-- Coproducts in the opposite category give products of copies of ℤ,
so unop turns the singular chain construction into singular cochains. -/
noncomputable def cohom (n : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ)ᵒᵖ n).obj (Opposite.op (ModuleCat.of ℤ ℤ))

noncomputable abbrev H (X : Type) [TopologicalSpace X] (n : ℕ) :=
  ((cohom n).obj (TopCat.of X)).unop

noncomputable def restrict {Y : Type} [TopologicalSpace Y] (P : Set Y) (n : ℕ) :
    H Y n ⟶ H P n :=
  ((cohom n).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).unop

def FreeOfTorsion (X : Type) [TopologicalSpace X] : Prop :=
  ∀ n : ℕ, Module.IsTorsionFree ℤ
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))

def diagonal (X : Type) {ι : Type} (r : Setoid ι) : Set (ι → X) :=
  {x | ∀ i j, r.r i j → x i = x j}

/-- For coordinate diagonals both restrictions are split surjections, so the
degree n part of the tensor product over ambient cohomology is the quotient
of ambient cohomology by the sum of the two degree n kernels. -/
theorem main : ∀ (X : Type) [TopologicalSpace X], FreeOfTorsion X →
    ∀ (m : ℕ) (r s : Setoid (Fin m)) (n : ℕ),
      let P := diagonal X r
      let Q := diagonal X s
      let K := LinearMap.ker (restrict P n).hom ⊔ LinearMap.ker (restrict Q n).hom
      ∃ e : (H (Fin m → X) n ⧸ K) ≃ₗ[ℤ] H ↥(P ∩ Q) n,
        ∀ a : H (Fin m → X) n, e (Submodule.Quotient.mk a) = restrict (P ∩ Q) n a := by sorry

end OMA.S_mo_40936
