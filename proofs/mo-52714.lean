import OMAStatements.S_mo_52714

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.Disproof_mo_52714

universe u

private abbrev R := ULift.{u} ℤ
private abbrev x : R.{u} := 2
private abbrev S := Localization.Away x.{u}
private abbrev A := CommRingCat.of R.{u}
private abbrev B := CommRingCat.of S.{u}
private abbrev φ : A.{u} ⟶ B.{u} := CommRingCat.ofHom (algebraMap R.{u} S.{u})
private noncomputable abbrev f : Spec B.{u} ⟶ Spec A.{u} := Spec.map φ

private instance : IsNoetherianRing R.{u} :=
  isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm

private instance : IsNoetherianRing S.{u} :=
  IsLocalization.isNoetherianRing (Submonoid.powers x.{u}) S.{u} inferInstance

private lemma fiber_dim (y : Spec A.{u}) :
    topologicalKrullDim (f.{u}.fiber y : Type u) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
  let : Subsingleton (f.{u}.fiber y) := ⟨fun a b ↦ by
    apply (f.{u}.fiberHomeo y).injective
    apply Subtype.ext
    apply (inferInstance : IsOpenImmersion f.{u}).base_open.injective
    exact (Set.mem_singleton_iff.mp (f.{u}.fiberHomeo y a).2).trans
      (Set.mem_singleton_iff.mp (f.{u}.fiberHomeo y b).2).symm⟩
  simpa only [Nat.cast_zero] using
    topologicalKrullDim_zero_of_discreteTopology (f.{u}.fiber y : Type u)

private lemma coherent_unit (X : Scheme.{u}) :
    OMA.S_mo_52714.Coherent (SheafOfModules.unit X.ringCatSheaf) := by
  refine ⟨?_, fun U _ ↦ ?_⟩
  · have e : SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u+1} ≅
        SheafOfModules.unit X.ringCatSheaf :=
      coproductUniqueIso (fun _ : PUnit.{u+1} ↦ SheafOfModules.unit X.ringCatSheaf)
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf : ObjectProperty X.Modules).prop_of_iso
      e (show (SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u+1}).IsQuasicoherent from inferInstance)
  · change Module.Finite Γ(X, U) Γ(X, U)
    infer_instance

private lemma not_finite : ¬ (algebraMap R.{u} S.{u}).Finite := by
  intro h
  have hx : x.{u} ≠ 0 := by
    intro he
    have := congrArg ULift.down he
    norm_num at this
  have : NoZeroDivisors R.{u} := (ULift.ringEquiv : R.{u} ≃+* ℤ).noZeroDivisors ℤ
  have hinj : Function.Injective (algebraMap R.{u} S.{u}) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  let := IsLocalHom.of_comap_surjective (algebraMap R.{u} S.{u})
    (h.to_isIntegral.comap_surjective hinj)
  have hu := (isUnit_map_iff (algebraMap R.{u} S.{u}) x.{u}).mp
    (IsLocalization.Away.algebraMap_isUnit (S := S.{u}) x.{u})
  have hv : IsUnit (2 : ℤ) := hu.map (ULift.ringEquiv : R.{u} ≃+* ℤ)
  norm_num [Int.isUnit_iff_abs_eq] at hv

private lemma finite_of_sections
    (h : Module.Finite Γ(Spec A.{u}, ⊤)
      Γ((Scheme.Modules.pushforward f.{u}).obj (SheafOfModules.unit (Spec B.{u}).ringCatSheaf), ⊤)) :
    (algebraMap R.{u} S.{u}).Finite := by
  have ht : f.{u}.appTop.hom.Finite := h
  let eA := Scheme.ΓSpecIso A.{u}
  let eB := Scheme.ΓSpecIso B.{u}
  have hc := (RingHom.Finite.of_surjective eB.hom.hom
    eB.commRingCatIsoToRingEquiv.surjective).comp ht
  change (algebraMap R.{u} S.{u}).Finite
  apply RingHom.Finite.of_comp_finite (f := eA.hom.hom)
  have hn : eB.hom.hom.comp f.{u}.appTop.hom =
      (algebraMap R.{u} S.{u}).comp eA.hom.hom :=
    congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality φ.{u})
  rw [← hn]
  exact hc

private noncomputable def zeroPushforwardIso {X Y : Scheme.{u}} (g : X ⟶ Y)
    {F : X.Modules} (I : InjectiveResolution F) :
    OMA.S_mo_52714.higherDirectImage g I 0 ≅ (Scheme.Modules.pushforward g).obj F := by
  let G := Scheme.Modules.pushforward g
  let K := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let T := K.sc' 0 0 1
  have hf : T.f = 0 := K.shape 0 0 (by decide)
  let c : KernelFork T.g := I.kernelFork.map G
  have hc : IsLimit c := KernelFork.mapIsLimit _ I.isLimitKernelFork G
  let L := ShortComplex.LeftHomologyData.ofIsLimitKernelFork T hf c hc
  change (K.sc 0).homology ≅ G.obj F
  exact ShortComplex.homologyMapIso
    (K.isoSc' 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)) ≪≫ L.homologyIso

end OMA.Disproof_mo_52714

open OMA.Disproof_mo_52714 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_52714.main) := by
  intro h
  let F : (Spec B).Modules := SheafOfModules.unit _
  obtain ⟨I, hI⟩ := h f 0 fiber_dim F (coherent_unit _)
  let e : OMA.S_mo_52714.higherDirectImage f I 0 ≅ (Scheme.Modules.pushforward f).obj F :=
    zeroPushforwardIso f I
  have hfin : Module.Finite Γ(Spec A, ⊤) Γ(OMA.S_mo_52714.higherDirectImage f I 0, ⊤) :=
    hI.2 ⊤ (isAffineOpen_top _)
  apply not_finite (finite_of_sections _)
  let E : (Spec A).Modules ⥤ ModuleCat Γ(Spec A, ⊤) :=
    SheafOfModules.evaluation (Spec A).ringCatSheaf (.op ⊤)
  let e' := (E.mapIso e).toLinearEquiv
  exact Module.Finite.equiv (show Γ(OMA.S_mo_52714.higherDirectImage f I 0, ⊤) ≃ₗ[Γ(Spec A, ⊤)]
    Γ((Scheme.Modules.pushforward f).obj F, ⊤) from e')
