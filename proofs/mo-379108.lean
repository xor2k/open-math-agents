import OMAStatements.S_mo_379108
import Mathlib

open OMA.S_mo_379108 CategoryTheory

private def prodMulEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) :
    FundamentalGroup (X × Y) (x₀, y₀) ≃* (FundamentalGroup X x₀ × FundamentalGroup Y y₀) where
  toFun p := (Path.Homotopic.projLeft p, Path.Homotopic.projRight p)
  invFun pq := Path.Homotopic.prod pq.1 pq.2
  left_inv p := Path.Homotopic.prod_projLeft_projRight p
  right_inv pq := Prod.ext (Path.Homotopic.projLeft_prod pq.1 pq.2)
    (Path.Homotopic.projRight_prod pq.1 pq.2)
  map_mul' p q := by
    apply Prod.ext
    · exact (FundamentalGroupoidFunctor.projLeft (TopCat.of X) (TopCat.of Y)).map_comp q p
    · exact (FundamentalGroupoidFunctor.projRight (TopCat.of X) (TopCat.of Y)).map_comp q p

theorem OMA.solution : type_of% @OMA.S_mo_379108.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _ x₀ y₀
    exact ⟨prodMulEquiv x₀ y₀⟩
  · intro X _ _ x₀ x₁
    exact ⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ x₁⟩
  · intro X _ x₀
    have hsub : Subsingleton (FundamentalGroup PUnit.{_} PUnit.unit) := by
      refine ⟨fun p q => ?_⟩
      induction p using Quotient.ind with
      | _ p =>
        induction q using Quotient.ind with
        | _ q =>
          have hpq : p = q := by ext t
          rw [hpq]
    have eProd := prodMulEquiv x₀ (PUnit.unit : PUnit.{_})
    let eProj : (FundamentalGroup X x₀ × FundamentalGroup PUnit.{_} PUnit.unit) ≃*
        FundamentalGroup X x₀ :=
      { toFun := Prod.fst
        invFun := fun g => (g, 1)
        left_inv := fun ⟨g, h⟩ => Prod.ext rfl (hsub.elim 1 h)
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact ⟨hsub, ⟨eProd.trans eProj⟩⟩
