import OMAStatements.S_mo_68787

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TopCat.Presheaf
open OMA.S_mo_68787

universe u

namespace OMA.Mo68787

noncomputable section

open Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X]

private abbrev genericMap (X : Scheme.{u}) [IsIntegral X] :
    Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

private abbrev genericPush (X : Scheme.{u}) [IsIntegral X] :
    ModuleCat.{u} X.functionField ⥤ X.Modules :=
  tilde.functor X.functionField ⋙ pushforward (genericMap X)

private lemma generic_mem {U : X.Opens} (hU : U ≠ ⊥) : genericPoint X ∈ U := by
  apply ((genericPoint_spec X).mem_open_set_iff U.isOpen).2
  simpa using (Opens.ne_bot_iff_nonempty U).mp hU

private lemma generic_preimage_top {U : X.Opens} (hU : genericPoint X ∈ U) :
    genericMap X ⁻¹ᵁ U = ⊤ := by
  let : Unique ↥(Spec X.functionField) := inferInstanceAs (Unique (PrimeSpectrum X.functionField))
  apply top_unique
  intro y _
  change genericMap X y ∈ U
  rw [Subsingleton.elim y (IsLocalRing.closedPoint X.functionField)]
  exact (Scheme.fromSpecStalk_closedPoint (x := genericPoint X)).symm ▸ hU

private lemma generic_preimage_bot {U : X.Opens} (hU : genericPoint X ∉ U) :
    genericMap X ⁻¹ᵁ U = ⊥ := by
  rw [show U = ⊥ from not_ne_iff.mp (mt generic_mem hU)]
  exact (genericMap X).preimage_bot

private lemma sections_bot_subsingleton {Y : Scheme.{u}} (M : Y.Modules) :
    Subsingleton Γ(M, (⊥ : Y.Opens)) :=
  AddCommGrpCat.subsingleton_of_isZero
    (TopCat.Sheaf.isTerminalOfEmpty ⟨M.presheaf, M.isSheaf⟩).isZero

private lemma isIso_toOpen_generic (N : ModuleCat.{u} X.functionField) {U : X.Opens}
    (hU : genericPoint X ∈ U) :
    IsIso (tilde.toOpen N (genericMap X ⁻¹ᵁ U)) := by
  rw [generic_preimage_top hU]
  infer_instance

private abbrev genericFiber (M : X.Modules) : ModuleCat.{u} X.functionField :=
  let M' : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat) := M.val
  ModuleCat.of (X.presheaf.stalk (genericPoint X))
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := (X : TopCat))
      M'.presheaf (genericPoint X))

private def genericSection (M : X.Modules) (U : X.Opens) :
    Γ(M, U) →+ Γ(tilde (genericFiber M), genericMap X ⁻¹ᵁ U) := by
  classical
  exact if h : genericPoint X ∈ U then
    (tilde.toOpen (genericFiber M) (genericMap X ⁻¹ᵁ U)).hom.toAddMonoidHom.comp
      (M.presheaf.germ U (genericPoint X) h).hom
    else 0

private lemma genericSection_apply (M : X.Modules) (U : X.Opens)
    (h : genericPoint X ∈ U) (s : Γ(M, U)) :
    genericSection M U s =
      tilde.toOpen (genericFiber M) (genericMap X ⁻¹ᵁ U)
        (M.presheaf.germ U (genericPoint X) h s) := by
  classical
  simp [genericSection, h]
  rfl

private lemma genericSection_smul (M : X.Modules) (U : X.Opens)
    (a : Γ(X, U)) (s : Γ(M, U)) :
    genericSection M U (a • s) = (genericMap X).app U a • genericSection M U s := by
  by_cases h : genericPoint X ∈ U
  · rw [genericSection_apply _ _ h, genericSection_apply _ _ h]
    have hg := PresheafOfModules.germ_smul (R := X.presheaf) M.val (genericPoint X) U h a s
    change M.presheaf.germ U (genericPoint X) h (a • s) = _ at hg
    rw [hg]
    let : Module X.functionField (genericFiber M) := (genericFiber M).isModule
    erw [(tilde.toOpen (genericFiber M) (genericMap X ⁻¹ᵁ U)).hom.map_smul]
    let b : X.functionField := X.presheaf.germ U (genericPoint X) h a
    let w : Γ(tilde (genericFiber M), genericMap X ⁻¹ᵁ U) :=
      tilde.toOpen (genericFiber M) _ (M.presheaf.germ U (genericPoint X) h s)
    exact (Scheme.Modules.smul_Spec_def b w).trans
      (congrArg (fun c : Γ(Spec X.functionField, genericMap X ⁻¹ᵁ U) => c • w)
        (CategoryTheory.congr_fun (Scheme.fromSpecStalk_app h) a).symm)
  · exact (generic_preimage_bot h ▸ sections_bot_subsingleton (tilde (genericFiber M))).elim _ _

private def toGeneric (M : X.Modules) : M ⟶ (genericPush X).obj (genericFiber M) where
  val :=
    { app U := ModuleCat.ofHom (R := X.ringCatSheaf.obj.obj U)
        (X := M.val.obj U) (Y := ((genericPush X).obj (genericFiber M)).val.obj U)
        { __ := genericSection M U.unop
          map_smul' := genericSection_smul M U.unop }
      naturality {U V} i := by
        ext s
        change Γ(M, U.unop) at s
        change genericSection M V.unop (M.presheaf.map i.unop.op s) =
          (tilde (genericFiber M)).presheaf.map ((Opens.map (genericMap X).base).map i.unop).op
            (genericSection M U.unop s)
        by_cases hV : genericPoint X ∈ V.unop
        · have hU : genericPoint X ∈ U.unop := i.unop.le hV
          rw [genericSection_apply _ _ hV, genericSection_apply _ _ hU,
            germ_res_apply M.presheaf i.unop (genericPoint X) hV]
          exact (congr($(tilde.toOpen_res (genericFiber M) _ _
            ((Opens.map (genericMap X).base).map i.unop))
            (M.presheaf.germ U.unop (genericPoint X) hU s))).symm
        · have hbot := generic_preimage_bot hV
          exact (hbot ▸ sections_bot_subsingleton (tilde (genericFiber M))).elim _ _ }

-- On an affine open the generic-point map comes from the ring homomorphism taking germs.
private lemma isQuasicoherent_genericPush (N : ModuleCat.{u} X.functionField) :
    ((genericPush X).obj N).IsQuasicoherent := by
  let M := (genericPush X).obj N
  refine SheafOfModules.QuasicoherentData.isQuasicoherent (R := X.ringCatSheaf)
    ({ I := { U : X.Opens // IsAffineOpen U ∧ genericPoint X ∈ U }
       X := Subtype.val
       coversTop := ?_
       presentation := ?_ } : SheafOfModules.QuasicoherentData (R := X.ringCatSheaf) M)
  · rw [Opens.coversTop_iff, IsOpenCover]
    apply top_unique
    intro x _
    obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, hx, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (⊤ : X.Opens) from trivial)
        (⊤ : X.Opens).isOpen
    exact Opens.mem_iSup.2 ⟨⟨U, hU, generic_mem ((Opens.ne_bot_iff_nonempty U).2 ⟨x, hx⟩)⟩, hx⟩
  · intro j
    let U := j.1
    let hU := j.2.1
    let f := hU.fromSpec
    let g := Spec.map (X.presheaf.germ U (genericPoint X) j.2.2)
    have hgf : g ≫ f = genericMap X := hU.fromSpecStalk_eq_fromSpecStalk j.2.2
    let P := (pushforward g).obj (tilde N)
    let L := (moduleSpecΓFunctor (R := Γ(X, U))).obj P
    let α : (tilde L : SheafOfModules.{u} (Spec Γ(X, U)).ringCatSheaf) ⟶
        (P : SheafOfModules.{u} (Spec Γ(X, U)).ringCatSheaf) := P.fromTildeΓ
    have hα : IsIso α := isIso_fromTildeΓ_pushforward (X.presheaf.germ U _ j.2.2) _
    let p : (tilde L).Presentation :=
      presentationTilde L Set.univ (by simp) _ (Submodule.span_eq _)
    let e : P ≅ M.restrict f :=
      ((restrictFunctorAdjCounitIso f).app P).symm ≪≫
        (restrictFunctor f).mapIso
          ((pushforwardComp g f).app (tilde N) ≪≫ (pushforwardCongr hgf).app (tilde N))
    let i := hU.isoSpec.hom
    let E := overEquiv U
    let R := restrictFunctor i
    let G := R ⋙ E.inverse
    have hG : PreservesColimitsOfSize.{u, u} G := inferInstance
    let eu : E.functor.obj (SheafOfModules.unit _) ≅ SheafOfModules.unit _ :=
      (overFunctorEquiv U).app (SheafOfModules.unit X.ringCatSheaf) ≪≫ restrictUnitIso U.ι
    let eG : SheafOfModules.unit _ ≅ G.obj (SheafOfModules.unit _) :=
      E.unitIso.app _ ≪≫ E.inverse.mapIso (eu ≪≫ (restrictUnitIso i).symm)
    let eM : G.obj P ≅ M.over U :=
      E.inverse.mapIso
        (R.mapIso e ≪≫ ((restrictFunctorComp i f).app M).symm ≪≫
          (restrictFunctorCongr (show i ≫ f = U.ι by
            change hU.isoSpec.hom ≫ hU.isoSpec.inv ≫ U.ι = _
            simp only [Iso.hom_inv_id_assoc])).app M ≪≫
          ((overFunctorEquiv U).app M).symm) ≪≫ (E.unitIso.app _).symm
    let p' : P.Presentation := @SheafOfModules.Presentation.ofIsIso
      _ _ _ (Spec Γ(X, U)).ringCatSheaf _ _ (tilde L) P α hα p
    let p'' : (G.obj P).Presentation := @SheafOfModules.Presentation.map
      _ _ _ (Spec Γ(X, U)).ringCatSheaf _ _ _ _ _ (X.ringCatSheaf.over U) _ _
      P p' G hG eG
    exact p''.ofIsIso eM.hom

-- The germ of an affine module sheaf is obtained by localization.
private lemma germ_injective_Spec {R : CommRingCat.{u}} [IsDomain R]
    (M : (Spec R).Modules) [M.IsQuasicoherent]
    (hTF : Module.IsTorsionFree R ((moduleSpecΓFunctor (R := R)).obj M)) :
    Function.Injective (M.presheaf.germ ⊤ (⊥ : PrimeSpectrum R) trivial) := by
  let L := (moduleSpecΓFunctor (R := R)).obj M
  let x : PrimeSpectrum R := ⊥
  let e := asIso M.fromTildeΓ
  have hL : Function.Injective (tilde.toStalk L x) := by
    let : Module R ((tilde L).presheaf.stalk x) :=
      tilde.instModuleCarrierCarrierStalkAbPresheaf L x
    let f : L →ₗ[R] (tilde L).presheaf.stalk x := (tilde.toStalk L x).hom
    have : IsLocalizedModule x.asIdeal.primeCompl f :=
      tilde.instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk L x
    apply (IsLocalizedModule.injective_iff_isRegular x.asIdeal.primeCompl f).2
    intro c
    have hc : (c : R) ≠ 0 := by
      intro h
      exact c.property (h.symm ▸ x.asIdeal.zero_mem)
    exact hTF.isSMulRegular (IsRegular.of_ne_zero hc)
  have hg : Function.Injective ((tilde L).presheaf.germ ⊤ x trivial) := by
    let j := tilde.isoTop L
    intro s t hst
    have he : tilde.toStalk L x (j.inv s) = tilde.toStalk L x (j.inv t) := by
      change ((tilde L).presheaf.germ ⊤ x trivial) (j.hom (j.inv s)) =
        ((tilde L).presheaf.germ ⊤ x trivial) (j.hom (j.inv t))
      have hji (v : Γ(tilde L, (⊤ : (Spec R).Opens))) : j.hom (j.inv v) = v :=
        CategoryTheory.congr_fun j.inv_hom_id v
      rw [hji, hji, hst]
    exact (ConcreteCategory.bijective_of_isIso j.inv).injective (hL he)
  intro s t hst
  let j := e.inv.app ⊤
  apply (ConcreteCategory.bijective_of_isIso j).injective
  apply hg
  change ((tilde L).presheaf.germ ⊤ x trivial) (e.inv.mapPresheaf.app (op ⊤) s) =
    ((tilde L).presheaf.germ ⊤ x trivial) (e.inv.mapPresheaf.app (op ⊤) t)
  exact (stalkFunctor_map_germ_apply ⊤ x trivial e.inv.mapPresheaf s).symm.trans <|
    (congrArg (fun y => (stalkFunctor (AddCommGrpCat.{u}) (show ↥(Spec R) from x)).map
      e.inv.mapPresheaf y) hst).trans (stalkFunctor_map_germ_apply ⊤ x trivial e.inv.mapPresheaf t)

private lemma germ_injective_affine (M : X.Modules) [M.IsQuasicoherent]
    (hTF : torsionFree M) {U : X.Opens} (hU : IsAffineOpen U) (hu : genericPoint X ∈ U) :
    Function.Injective (M.presheaf.germ U (genericPoint X) hu) := by
  let R := Γ(X, U)
  let f := hU.fromSpec
  let Z := f ''ᵁ (⊤ : (Spec R).Opens)
  let V := M.restrict f
  have hZ : Z = U := f.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  have hne : U ≠ ⊥ := (Opens.ne_bot_iff_nonempty U).2 ⟨_, hu⟩
  let : Nonempty U := ⟨⟨_, hu⟩⟩
  have hDom : IsDomain R := IsIntegral.component_integral U
  let : Nonempty Z := ⟨⟨genericPoint X, hZ.symm ▸ hu⟩⟩
  have hTZ : Module.IsTorsionFree Γ(X, Z) Γ(M, Z) := hTF Z (hZ ▸ hne)
  have hTV : Module.IsTorsionFree R ((moduleSpecΓFunctor (R := R)).obj V) := by
    constructor
    intro r hr s t hst
    let j := M.restrictAppIso f ⊤
    let e := (Scheme.ΓSpecIso R).inv ≫ (f.appIso ⊤).inv
    have he : e r ≠ 0 := by
      intro h
      apply hr.ne_zero
      exact (ConcreteCategory.bijective_of_isIso e).injective (h.trans e.hom.map_zero.symm)
    apply (ConcreteCategory.bijective_of_isIso j.hom).injective
    apply hTZ.isSMulRegular (IsRegular.of_ne_zero he)
    have hsmul (v : Γ(V, (⊤ : (Spec R).Opens))) :
        j.hom (r • v) = e r • j.hom v := by
      rw [Scheme.Modules.smul_Spec_def]
      exact smul_restrictAppIso_hom_apply f M ⊤ ((Scheme.ΓSpecIso R).inv r) v
    exact (hsmul s).symm.trans ((congrArg (fun v => j.hom v) hst).trans (hsmul t))
  let x : PrimeSpectrum R := ⊥
  have hp : f x = genericPoint X := by
    change f (⊥ : PrimeSpectrum R) = genericPoint X
    rw [← genericPoint_eq_bot_of_affine R]
    exact genericPoint_eq_of_isOpenImmersion f
  let P (W : X.Opens) (y : X) :=
    ∀ hy : y ∈ W, Function.Injective (M.presheaf.germ W y hy)
  suffices hh : P Z (f x) from ((congrArg₂ P hZ hp) ▸ hh) hu
  intro hy
  have hh : V.presheaf.germ ⊤ x trivial ≫ (restrictStalkNatIso f x).hom.app M =
      M.presheaf.germ Z (f x) hy := germ_restrictStalkNatIso_hom_app (U := ⊤) f x M trivial
  rw [← hh]
  exact (ConcreteCategory.bijective_of_isIso ((restrictStalkNatIso f x).hom.app M)).injective.comp
    (germ_injective_Spec V hTV)

private lemma germ_injective_generic (M : X.Modules) [M.IsQuasicoherent]
    (hTF : torsionFree M) {U : X.Opens} (hu : genericPoint X ∈ U) :
    Function.Injective (M.presheaf.germ U (genericPoint X) hu) := by
  intro s t hst
  refine TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ U s t fun x hx => ?_
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  have hηV := generic_mem ((Opens.ne_bot_iff_nonempty V).2 ⟨x, hxV⟩)
  let i : V ⟶ U := homOfLE hVU
  have hres : M.presheaf.map i.op s = M.presheaf.map i.op t :=
    germ_injective_affine M hTF hV hηV (by simpa only [germ_res_apply] using hst)
  simpa only [germ_res_apply] using congrArg (M.presheaf.germ V x hxV) hres

private lemma toGeneric_app_apply (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    (toGeneric M).app U s = genericSection M U s := rfl

private lemma mono_toGeneric (M : X.Modules) [M.IsQuasicoherent] (hTF : torsionFree M) :
    Mono (toGeneric M) := by
  have hU (U : X.Opens) : Function.Injective ((toGeneric M).app U) := by
    intro s t hst
    by_cases h : U = ⊥
    · subst U
      exact (sections_bot_subsingleton M).elim _ _
    · have hη := generic_mem h
      rw [toGeneric_app_apply, toGeneric_app_apply, genericSection_apply _ _ hη,
        genericSection_apply _ _ hη] at hst
      let : IsIso (tilde.toOpen (genericFiber M) (genericMap X ⁻¹ᵁ U)) :=
        isIso_toOpen_generic (genericFiber M) hη
      exact germ_injective_generic M hTF hη
        ((ConcreteCategory.bijective_of_isIso (tilde.toOpen _ _)).injective hst)
  constructor
  intro A g h e
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply hU U
  exact congrArg (fun f : A ⟶ (genericPush X).obj (genericFiber M) => f.app U s) e

private def isoToGenericOfRetraction (M : X.Modules)
    (r : (genericPush X).obj (genericFiber M) ⟶ M) (hr : toGeneric M ≫ r = 𝟙 M) :
    M ≅ (genericPush X).obj (genericFiber M) where
  hom := toGeneric M
  inv := r
  hom_inv_id := hr
  inv_hom_id := by
    let N := genericFiber M
    let Q := (genericPush X).obj N
    let e : Q ⟶ Q := r ≫ toGeneric M
    have he : toGeneric M ≫ e = toGeneric M := by simp [e, ← Category.assoc, hr]
    change e = 𝟙 Q
    apply Scheme.Modules.hom_ext
    intro U
    ext y
    change e.app U y = y
    by_cases hU : genericPoint X ∈ U
    · let : IsIso (tilde.toOpen N (genericMap X ⁻¹ᵁ U)) := isIso_toOpen_generic N hU
      obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso
        (tilde.toOpen N (genericMap X ⁻¹ᵁ U))).surjective y
      -- Represent the generic germ by a section on a smaller nonempty open.
      obtain ⟨V, hVU, hV, s, hs⟩ := M.presheaf.exists_le_germ_eq z hU
      let i : V ⟶ U := homOfLE hVU
      have hres : Q.presheaf.map i.op y = (toGeneric M).app V s := by
        rw [toGeneric_app_apply, genericSection_apply _ _ hV, hs, ← hz]
        exact congr($(tilde.toOpen_res N _ _
          ((Opens.map (genericMap X).base).map i)) z)
      have hIso' : IsIso ((Opens.map (genericMap X).base).map i) :=
        (PartialOrder.isIso_iff_eq _).2
          ((generic_preimage_top hV).trans (generic_preimage_top hU).symm)
      have hIso : IsIso (Q.presheaf.map i.op) :=
        inferInstanceAs (IsIso ((tilde N).presheaf.map
          ((Opens.map (genericMap X).base).map i).op))
      apply (ConcreteCategory.bijective_of_isIso (Q.presheaf.map i.op)).injective
      have hNat : Q.presheaf.map i.op (e.app U y) =
          e.app V (Q.presheaf.map i.op y) :=
        (congrArg (fun (k : Γ(Q, U) ⟶ Γ(Q, V)) => k y) (e.mapPresheaf.naturality i.op)).symm
      rw [hNat, hres]
      exact congrArg (fun (k : M ⟶ Q) => k.app V s) he
    · have hbot := generic_preimage_bot hU
      exact (hbot ▸ sections_bot_subsingleton (tilde N)).elim _ _

private def genericEvalIso (U : X.Opens) (hU : genericPoint X ∈ U) :
    forget₂ (ModuleCat.{u} X.functionField) AddCommGrpCat.{u} ≅
      genericPush X ⋙ toPresheafOfModules X ⋙
        PresheafOfModules.evaluation X.ringCatSheaf.obj (op U) ⋙
        forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u} :=
  NatIso.ofComponents (fun N =>
    have : IsIso (tilde.toOpen N (genericMap X ⁻¹ᵁ U)) := isIso_toOpen_generic N hU
    let j := asIso (tilde.toOpen N (genericMap X ⁻¹ᵁ U))
    let k := (forget₂ (ModuleCat.{u} X.functionField) AddCommGrpCat.{u}).mapIso j
    k) (by
    intro M N f
    ext m
    exact (congr($(tilde.toOpen_map_app f (genericMap X ⁻¹ᵁ U)) m)).symm)

-- Sections on nonempty opens are the underlying groups of the vector spaces,
-- and sections on the empty open are zero.
private lemma genericPush_preservesCoproducts (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (genericPush X) := by
  constructor
  intro K
  constructor
  intro c hc
  refine ⟨isColimitOfReflects (toPresheafOfModules X)
    (PresheafOfModules.evaluationJointlyReflectsColimits _ _ fun U => ?_)⟩
  let E := PresheafOfModules.evaluation.{u} X.ringCatSheaf.obj U
  change IsColimit ((genericPush X ⋙ toPresheafOfModules X ⋙ E).mapCocone c)
  by_cases hU : genericPoint X ∈ U.unop
  · let G := forget₂ (ModuleCat.{u} ↑(X.ringCatSheaf.obj.obj U)) AddCommGrpCat.{u}
    let : ReflectsColimitsOfShape (Discrete I) G :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    apply isColimitOfReflects G
    exact IsColimit.mapCoconeEquiv (genericEvalIso U.unop hU)
      (isColimitOfPreserves (forget₂ (ModuleCat.{u} X.functionField) AddCommGrpCat.{u}) hc)
  · have hbot := generic_preimage_bot hU
    let isZeroEval (N : ModuleCat.{u} X.functionField) :
        IsZero ((genericPush X ⋙ toPresheafOfModules X ⋙ E).obj N) :=
      have : Subsingleton ↑((genericPush X ⋙ toPresheafOfModules X ⋙ E).obj N) := by
        change Subsingleton Γ(tilde N, genericMap X ⁻¹ᵁ U.unop)
        exact hbot ▸ sections_bot_subsingleton (tilde N)
      ModuleCat.isZero_of_subsingleton _
    exact { desc := fun _ => 0
            fac := fun _ j => (isZeroEval (K.obj j)).eq_of_src _ _
            uniq := fun _ _ _ => (isZeroEval c.pt).eq_of_src _ _ }

private def genericPushIsoCoproduct (N : ModuleCat.{u} X.functionField) :
    (genericPush X).obj N ≅
      ∐ fun _ : Module.Basis.ofVectorSpaceIndex X.functionField N => rationalFunctions X := by
  let K := X.functionField
  let I := Module.Basis.ofVectorSpaceIndex K N
  let b := Module.Basis.ofVectorSpace K N
  let : PreservesColimitsOfShape (Discrete I) (genericPush X) :=
    genericPush_preservesCoproducts I
  let hc := isColimitOfPreserves (genericPush X) (ModuleCat.finsuppCoconeIsColimit K K I)
  let e : (Discrete.functor fun _ : I => ModuleCat.of K K) ⋙ genericPush X ≅
      Discrete.functor (fun _ : I => rationalFunctions X) :=
    Discrete.natIso fun _ => (pushforward (genericMap X)).mapIso tildeSelf
  exact (genericPush X).mapIso b.repr.toModuleIso ≪≫
    (((IsColimit.precomposeHomEquiv e.symm _).symm hc).coconePointUniqueUpToIso
      (coproductIsCoproduct _))

end
end OMA.Mo68787

open OMA.Mo68787 in
theorem OMA.solution : type_of% @OMA.S_mo_68787.main := by
  intro X _ F hTF hInj
  let M := F.obj
  have : M.IsQuasicoherent := F.property
  let Q : (quasiCoherent X).FullSubcategory :=
    ⟨(genericPush X).obj (genericFiber M), isQuasicoherent_genericPush (genericFiber M)⟩
  let f : F ⟶ Q := ObjectProperty.homMk (toGeneric M)
  have : Mono (toGeneric M) := mono_toGeneric M hTF
  have : Mono f := (quasiCoherent X).ι.mono_of_mono_map (show Mono (toGeneric M) from inferInstance)
  obtain ⟨r, hr⟩ := Injective.factors (𝟙 F) f
  have h := congrArg (fun k : F ⟶ F => k.hom) hr
  exact ⟨_, ⟨isoToGenericOfRetraction M r.hom h ≪≫ genericPushIsoCoproduct (genericFiber M)⟩⟩
