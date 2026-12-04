import OMAStatements.S_mo_346025

open OMA.S_mo_346025
open CategoryTheory

namespace OMA.KleinFourCounterexample

lemma homologyFinrankLe {k : Type} [Field k]
    (C : CochainComplex (ModuleCat k) ℤ) (i : ℤ)
    [FiniteDimensional k (C.X i)] :
    Module.finrank k (C.homology i) ≤ Module.finrank k (C.X i) := by
  have hi : Function.Injective (C.iCycles i).hom :=
    (ModuleCat.mono_iff_injective (C.iCycles i)).mp (by infer_instance)
  letI : FiniteDimensional k (C.cycles i) :=
    FiniteDimensional.of_injective (C.iCycles i).hom hi
  have hπ : Function.Surjective (C.homologyπ i).hom :=
    (ModuleCat.epi_iff_surjective (C.homologyπ i)).mp (by infer_instance)
  exact (LinearMap.finrank_le_finrank_of_surjective hπ).trans
    (LinearMap.finrank_le_finrank_of_injective hi)

lemma tateZeroFinrankLe {k G : Type} [Field k] [Group G] [Fintype G]
    (A : Rep.{0} k G) [FiniteDimensional k A] :
    Module.finrank k (tateCohomology A 0) ≤ Module.finrank k A := by
  let e : (tateComplex A).X 0 ≅ ModuleCat.of k A := by
    change (groupCohomology.inhomogeneousCochains A).X 0 ≅ ModuleCat.of k A
    exact groupCohomology.cochainsIso₀ A
  letI : FiniteDimensional k ((tateComplex A).X 0) :=
    FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective
  calc
    Module.finrank k (tateCohomology A 0) ≤
        Module.finrank k ((tateComplex A).X 0) :=
      homologyFinrankLe (tateComplex A) 0
    _ = Module.finrank k A := e.toLinearEquiv.finrank_eq

abbrev KleinGroup := Multiplicative (ZMod 2 × ZMod 2)

noncomputable abbrev trivialLine : Rep.{0} (ZMod 2) KleinGroup :=
  Rep.trivial (ZMod 2) KleinGroup (ZMod 2)

def coordinateHom (a b : ZMod 2) : Additive KleinGroup →+ ZMod 2 where
  toFun x :=
    let v := Multiplicative.toAdd (Additive.toMul x)
    a * v.1 + b * v.2
  map_zero' := by
    change a * 0 + b * 0 = 0
    simp
  map_add' x y := by
    let u := Multiplicative.toAdd (Additive.toMul x)
    let v := Multiplicative.toAdd (Additive.toMul y)
    change a * (u.1 + v.1) + b * (u.2 + v.2) =
      (a * u.1 + b * u.2) + (a * v.1 + b * v.2)
    ring

lemma homFinrankGeTwo :
    2 ≤ Module.finrank (ZMod 2) (Additive KleinGroup →+ ZMod 2) := by
  letI : Finite (Additive KleinGroup →+ ZMod 2) :=
    Finite.of_injective
      (fun f : Additive KleinGroup →+ ZMod 2 => (f : Additive KleinGroup → ZMod 2))
      (fun _ _ h => AddMonoidHom.ext (congrFun h))
  letI : FiniteDimensional (ZMod 2) (Additive KleinGroup →+ ZMod 2) :=
    Module.Finite.of_finite
  let x : Additive KleinGroup :=
    Additive.ofMul (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
  let y : Additive KleinGroup :=
    Additive.ofMul (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))
  let ev : (Additive KleinGroup →+ ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun f => (f x, f y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : Function.Surjective ev := by
    rintro ⟨a, b⟩
    refine ⟨coordinateHom a b, ?_⟩
    change (a * 1 + b * 0, a * 0 + b * 1) = (a, b)
    simp
  simpa only [Module.finrank_prod, Module.finrank_self] using
    (LinearMap.finrank_le_finrank_of_surjective hev)

lemma extFinrankGeTwo :
    2 ≤ Module.finrank (ZMod 2)
      (((Ext (ZMod 2) (Rep.{0} (ZMod 2) KleinGroup) 1).obj
        (Opposite.op trivialLine)).obj trivialLine) := by
  let e := (groupCohomology.H1IsoOfIsTrivial trivialLine).symm ≪≫
    groupCohomologyIsoExt trivialLine 1
  exact homFinrankGeTwo.trans_eq e.toLinearEquiv.finrank_eq

end OMA.KleinFourCounterexample

open OMA.KleinFourCounterexample

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346025.main) := by
  intro h
  letI : FiniteDimensional (ZMod 2) trivialLine := by
    change FiniteDimensional (ZMod 2) (ZMod 2)
    infer_instance
  let A : Rep.{0} (ZMod 2) KleinGroup := (Rep.ihom trivialLine).obj trivialLine
  let e : A ≃ₗ[ZMod 2] ZMod 2 := by
    change (ZMod 2 →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] ZMod 2
    exact LinearMap.ringLmapEquivSelf (ZMod 2) (ZMod 2) (ZMod 2)
  letI : FiniteDimensional (ZMod 2) A :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  have hT : Module.finrank (ZMod 2) (tateCohomology A 0) ≤ 1 := by
    calc
      Module.finrank (ZMod 2) (tateCohomology A 0) ≤ Module.finrank (ZMod 2) A :=
        tateZeroFinrankLe A
      _ = 1 := e.finrank_eq.trans (Module.finrank_self (ZMod 2))
  have hbad : (2 : ℕ) ≤ 1 :=
    (extFinrankGeTwo.trans (h (ZMod 2) KleinGroup trivialLine 0)).trans hT
  omega
