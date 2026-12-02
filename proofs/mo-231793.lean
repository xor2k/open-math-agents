import OMAStatements.S_mo_231793

/-!
The unit of pullback and pushforward induces a map from the sectionwise tensor product
to the pushforward of the pullback. On a nonempty affine open, the affine equivalence for
quasi-coherent modules identifies this map with extension of scalars to the function field.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

noncomputable section

namespace OMA.S_mo_231793

universe u

variable {X Y : Scheme.{u}}

private abbrev sections (M : X.Modules) (U : X.Opens) :=
  M.val.obj (op U)

private abbrev sectionRing (X : Scheme.{u}) (U : X.Opens) :=
  (X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U)

private abbrev scalars (f : Y ⟶ X) (U : X.Opens) :
    sectionRing X U →+* sectionRing Y (f ⁻¹ᵁ U) :=
  (f.toRingCatSheafHom.hom.app (op U)).hom

private def extendedComparison (f : Y ⟶ X) {M : X.Modules} {P : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward f).obj P) (U : X.Opens) :
    (ModuleCat.extendScalars (scalars f U)).obj (sections M U) ⟶
      sections P (f ⁻¹ᵁ U) :=
  ((ModuleCat.extendRestrictScalarsAdj (scalars f U)).homEquiv
    (sections M U) (sections P (f ⁻¹ᵁ U))).symm (a.val.app (op U))

private def tensorSwap (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) :
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)).val).obj
        (op U) ≅
      (ModuleCat.restrictScalars (scalars f U)).obj
        ((ModuleCat.extendScalars (scalars f U)).obj (sections M U)) :=
  (TensorProduct.comm (sectionRing X U) _ _).toModuleIso

private def sectionComparison (f : Y ⟶ X) {M : X.Modules} {P : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward f).obj P) (U : X.Opens) :
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)).val).obj
        (op U) ⟶ sections ((Scheme.Modules.pushforward f).obj P) U :=
  (tensorSwap f M U).hom ≫ (ModuleCat.restrictScalars (scalars f U)).map
    (extendedComparison f a U)

private def presheafComparison (f : Y ⟶ X) {M : X.Modules} {P : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward f).obj P) :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)).val ⟶
      ((Scheme.Modules.pushforward f).obj P).val where
  app U := sectionComparison f a U.unop
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m k
    let j := (Opens.map f.base).map i.unop
    let k' : sectionRing Y (f ⁻¹ᵁ U.unop) := k
    let : Module (sectionRing Y (f ⁻¹ᵁ U.unop)) (sections P (f ⁻¹ᵁ U.unop)) :=
      (sections P (f ⁻¹ᵁ U.unop)).isModule
    change (Y.ringCatSheaf.obj.map j.op k') •
        (show sections P (f ⁻¹ᵁ V.unop) from a.val.app V (M.val.map i m)) =
      P.val.map j.op (k' • (show sections P (f ⁻¹ᵁ U.unop) from a.val.app U m))
    exact (congrArg
      (fun z : sections P (f ⁻¹ᵁ V.unop) ↦ Y.ringCatSheaf.obj.map j.op k' • z)
      (PresheafOfModules.naturality_apply a.val i m)).trans
        (P.val.map_smul j.op k' (a.val.app U m)).symm

private lemma restrictScalarsIsEquivalence {R S : Type u} [Ring R] [Ring S]
    (φ : R →+* S) (hφ : Function.Bijective φ) :
    (ModuleCat.restrictScalars.{u} φ).IsEquivalence := by
  let e := RingEquiv.ofBijective φ hφ
  exact inferInstanceAs (ModuleCat.restrictScalars.{u} e.toRingHom).IsEquivalence

private abbrev evalAt (X : Scheme.{u}) (U : X.Opens) :
    X.Modules ⥤ ModuleCat.{u} (sectionRing X U) :=
  SheafOfModules.evaluation (R := X.ringCatSheaf) (op U)

private abbrev specSectionChange (R : CommRingCat.{u}) :
    ModuleCat.{u} (sectionRing (Spec R) ⊤) ⥤ ModuleCat.{u} R :=
  ModuleCat.restrictScalars
    ((Spec R).ringCatSheaf.obj.map
      ((Limits.initialOpOfTerminal Limits.isTerminalTop).to (op ⊤))).hom ⋙
  ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom

private instance (R : CommRingCat.{u}) : (specSectionChange R).IsEquivalence := by
  let i : op (⊤ : (Spec R).Opens) ⟶ op ⊤ :=
    (Limits.initialOpOfTerminal Limits.isTerminalTop).to _
  have : IsIso i := by
    rw [Subsingleton.elim i (𝟙 _)]
    infer_instance
  let F : ModuleCat.{u} (sectionRing (Spec R) ⊤) ⥤ ModuleCat.{u} (sectionRing (Spec R) ⊤) :=
    ModuleCat.restrictScalars ((Spec R).ringCatSheaf.obj.map i).hom
  let G : ModuleCat.{u} (sectionRing (Spec R) ⊤) ⥤ ModuleCat.{u} R :=
    ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom
  have hF : F.IsEquivalence := restrictScalarsIsEquivalence _
    (ConcreteCategory.bijective_of_isIso ((Spec R).ringCatSheaf.obj.map i))
  have hG : G.IsEquivalence := restrictScalarsIsEquivalence _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)
  exact Functor.isEquivalence_trans F G

private def specSectionIso (R : CommRingCat.{u}) :
    evalAt (Spec R) ⊤ ⋙ specSectionChange R ≅ moduleSpecΓFunctor := by
  refine NatIso.ofComponents (fun M ↦ ?_) ?_
  · exact Iso.refl _
  · intro M N q
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- Maps out of a quasi-coherent module on an affine scheme are determined by global sections. -/
private lemma evalAtSpec_bijective (R : CommRingCat.{u})
    (M P : (Spec R).Modules) [M.IsQuasicoherent] (V : (Spec R).Opens) (hV : V = ⊤) :
    Function.Bijective (fun q : M ⟶ P ↦ (evalAt (Spec R) V).map q) := by
  subst V
  let a := tilde.adjunction (R := R)
  have he : IsIso (a.counit.app M) :=
    inferInstanceAs (IsIso M.fromTildeΓ)
  let e := (Iso.homCongr (asIso (a.counit.app M)).symm (Iso.refl P)).trans
    (a.homEquiv (moduleSpecΓFunctor.obj M) P)
  have h : (fun q : M ⟶ P ↦ moduleSpecΓFunctor.map q) = e := by
    funext q
    change moduleSpecΓFunctor.map q = a.homEquiv _ _ (a.counit.app M ≫ q ≫ 𝟙 P)
    simp only [Category.comp_id]
    rw [a.homEquiv_unit, Functor.map_comp, ← Category.assoc, a.right_triangle_components,
      Category.id_comp]
  have h' : Function.Bijective (fun q : M ⟶ P ↦ moduleSpecΓFunctor.map q) := by
    rw [h]
    exact e.bijective
  let t := specSectionIso R
  let e' := Iso.homCongr (t.app M) (t.app P)
  have h'' : Function.Bijective (e' ∘ fun q : M ⟶ P ↦
      (specSectionChange R).map ((evalAt (Spec R) ⊤).map q)) := by
    convert h' using 1
    funext q
    change (t.app M).inv ≫ (evalAt (Spec R) ⊤ ⋙ specSectionChange R).map q ≫
      (t.app P).hom = _
    apply ModuleCat.hom_ext
    ext x
    rfl
  have hb : Function.Bijective (fun q : sections M ⊤ ⟶ sections P ⊤ ↦
      (specSectionChange R).map q) :=
    ⟨(specSectionChange R).map_injective, (specSectionChange R).map_surjective⟩
  exact (hb.of_comp_iff' _).1 ((e'.bijective.of_comp_iff' _).1 h'')

private lemma evalAtOpenImmersion_bijective (R : CommRingCat.{u})
    (i : Spec R ⟶ X) [IsOpenImmersion i] (M : X.Modules) [M.IsQuasicoherent]
    (P : (Spec R).Modules) (U : X.Opens) (hV : i ⁻¹ᵁ U = ⊤)
    (hU : i ''ᵁ (i ⁻¹ᵁ U) = U) :
    Function.Bijective (fun q : M ⟶ (Scheme.Modules.pushforward i).obj P ↦
      (evalAt X U).map q) := by
  let a := Scheme.Modules.restrictAdjunction i
  let e := a.homEquiv M P
  let v := (evalAt X U).map (a.unit.app M)
  have hv : IsIso v := by
    have hh : IsIso ((a.unit.app M).app U) := by
      change IsIso (M.presheaf.map (homOfLE (i.image_preimage_le U)).op)
      have : IsIso (homOfLE (i.image_preimage_le U)) := by
        rw [show homOfLE (i.image_preimage_le U) = eqToHom hU from Subsingleton.elim _ _]
        infer_instance
      infer_instance
    exact (ConcreteCategory.isIso_iff_bijective v).2
      (ConcreteCategory.bijective_of_isIso ((a.unit.app M).app U))
  have hi := i.isIso_app U (by rw [← hU, ← i.image_top_eq_opensRange]; exact i.image_mono le_top)
  let c := ModuleCat.restrictScalars.{u} (scalars i U)
  have hc : c.IsEquivalence :=
    restrictScalarsIsEquivalence (scalars i U) (ConcreteCategory.bijective_of_isIso (i.app U))
  let V := i ⁻¹ᵁ U
  have heval := evalAtSpec_bijective R (M.restrict i) P V hV
  let e' := (Functor.FullyFaithful.ofFullyFaithful c).homEquiv
    (X := sections (M.restrict i) V) (Y := sections P V)
  let e'' := Iso.homCongr (asIso v).symm
    (Iso.refl (sections ((Scheme.Modules.pushforward i).obj P) U))
  have h : (fun q : M ⟶ (Scheme.Modules.pushforward i).obj P ↦ (evalAt X U).map q) ∘ e =
      e'' ∘ e' ∘ (fun q : M.restrict i ⟶ P ↦ (evalAt (Spec R) V).map q) := by
    funext q
    change (evalAt X U).map (a.homEquiv M P q) =
      v ≫ c.map ((evalAt (Spec R) V).map q) ≫ 𝟙 _
    rw [a.homEquiv_unit]
    let q' := c.map ((evalAt (Spec R) V).map q)
    exact ((evalAt X U).map_comp (a.unit.app M) ((Scheme.Modules.pushforward i).map q)).trans
      (congrArg (fun z ↦ v ≫ z) (Category.comp_id q')).symm
  exact (Function.Bijective.of_comp_iff _ e.bijective).1
    (h ▸ e''.bijective.comp (e'.bijective.comp heval))

private lemma evalAtComp_bijective (R : CommRingCat.{u})
    (i : Spec R ⟶ X) [IsOpenImmersion i] (g : Y ⟶ Spec R)
    (M : X.Modules) [M.IsQuasicoherent] (P : Y.Modules)
    (U : X.Opens) (hV : i ⁻¹ᵁ U = ⊤) (hU : i ''ᵁ (i ⁻¹ᵁ U) = U) :
    Function.Bijective (fun q : M ⟶ (Scheme.Modules.pushforward (g ≫ i)).obj P ↦
      (evalAt X U).map q) := by
  let e := (Scheme.Modules.pushforwardComp g i).app P
  let e' := (evalAt X U).mapIso e
  have h : (fun q : M ⟶ (Scheme.Modules.pushforward (g ≫ i)).obj P ↦
      (evalAt X U).map q) ∘ e.homToEquiv =
      e'.homToEquiv ∘ (fun q : M ⟶ (Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pushforward g).obj P) ↦ (evalAt X U).map q) := by
    funext q
    exact (evalAt X U).map_comp q e.hom
  exact (Function.Bijective.of_comp_iff _ e.homToEquiv.bijective).1
    (h ▸ e'.homToEquiv.bijective.comp
      (evalAtOpenImmersion_bijective R i M ((Scheme.Modules.pushforward g).obj P) U hV hU))

private lemma subsingletonSpec_quasicoherent (K : CommRingCat.{u}) [Subsingleton (Spec K)]
    (P : (Spec K).Modules) : P.IsQuasicoherent := by
  apply (isQuasicoherent_iff_isIso_fromTildeΓ P).2
  apply (isIso_iff_of_reflects_iso P.fromTildeΓ modulesSpecToSheaf).1
  apply TopCat.Sheaf.isIso_iff_isIso_basis (B := fun _ : Unit ↦ ⊤)
  · apply Opens.isBasis_iff_nbhd.2
    intro V x hx
    refine ⟨⊤, ⟨(), rfl⟩, trivial, fun y _ ↦ ?_⟩
    exact (Subsingleton.elim (α := Spec K) x y) ▸ hx
  · intro j
    let a := tilde.adjunction (R := K)
    change IsIso (moduleSpecΓFunctor.map (a.counit.app P))
    exact isIso_of_hom_comp_eq_id (a.unit.app (moduleSpecΓFunctor.obj P))
      (a.right_triangle_components P)

private lemma evalAtSpec_essSurj (R : CommRingCat.{u}) (V : (Spec R).Opens) (hV : V = ⊤)
    (W : ModuleCat.{u} (sectionRing (Spec R) V)) :
    ∃ P : (Spec R).Modules, Nonempty ((evalAt (Spec R) V).obj P ≅ W) := by
  subst V
  let c := specSectionChange R
  let P := tilde (c.obj W)
  let e : c.obj ((evalAt (Spec R) ⊤).obj P) ≅ c.obj W :=
    (specSectionIso R).app P ≪≫ (tilde.isoTop _).symm
  exact ⟨P, ⟨(Functor.FullyFaithful.ofFullyFaithful c).preimageIso e⟩⟩

/-- Adjunction identifies precomposition by the scalar-extension comparison with evaluation
on morphisms into pushforwards. Over a one-point spectrum, every module of sections can be
used as a target for this test. -/
private lemma isIso_extendedComparison (K : CommRingCat.{u}) [Subsingleton (Spec K)]
    (f : Spec K ⟶ X) (M : X.Modules) (U : X.Opens) (hV : f ⁻¹ᵁ U = ⊤)
    (h : ∀ Q : (Spec K).Modules,
      Function.Bijective (fun q : M ⟶ (Scheme.Modules.pushforward f).obj Q ↦
        (evalAt X U).map q)) :
    IsIso (extendedComparison f ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
      U) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let A := evalAt X U
  let V := f ⁻¹ᵁ U
  let B := evalAt (Spec K) V
  let N := (Scheme.Modules.pullback f).obj M
  let c := ModuleCat.extendRestrictScalarsAdj (scalars f U)
  let W := (ModuleCat.extendScalars (scalars f U)).obj (A.obj M)
  let b : W ⟶ B.obj N := extendedComparison f (a.unit.app M) U
  have test (Q : (Spec K).Modules) :
      Function.Bijective (fun t : B.obj N ⟶ B.obj Q ↦ b ≫ t) := by
    have := subsingletonSpec_quasicoherent K N
    have hB := evalAtSpec_bijective K N Q V hV
    let e := (c.homEquiv (A.obj M) (B.obj Q)).symm
    let d := a.homEquiv M Q
    have heq : (fun t : B.obj N ⟶ B.obj Q ↦ b ≫ t) ∘ (fun t : N ⟶ Q ↦ B.map t) =
        e ∘ (fun q : M ⟶ (Scheme.Modules.pushforward f).obj Q ↦ A.map q) ∘ d := by
      funext t
      change b ≫ B.map t = e (A.map (a.homEquiv M Q t))
      apply (c.homEquiv (A.obj M) (B.obj Q)).injective
      let eN := c.homEquiv (A.obj M) (B.obj N)
      let eQ := c.homEquiv (A.obj M) (B.obj Q)
      change eQ (b ≫ B.map t) = eQ (eQ.symm (A.map (d t)))
      let t' := A.map ((Scheme.Modules.pushforward f).map t)
      have hN : eN b = A.map (a.unit.app M) := eN.apply_symm_apply _
      have h₁ := c.homEquiv_naturality_right b (B.map t)
      have h₂ : eN b ≫ t' = A.map (a.unit.app M) ≫ t' :=
        congrArg (fun z : A.obj M ⟶ A.obj ((Scheme.Modules.pushforward f).obj N) ↦ z ≫ t') hN
      exact h₁.trans (h₂.trans ((A.map_comp (a.unit.app M)
        ((Scheme.Modules.pushforward f).map t)).symm.trans (eQ.apply_symm_apply _).symm))
    exact (Function.Bijective.of_comp_iff _ hB).1 (heq ▸ e.bijective.comp ((h Q).comp d.bijective))
  obtain ⟨Q, ⟨e⟩⟩ := evalAtSpec_essSurj K V hV W
  obtain ⟨t, ht⟩ := (test Q).surjective e.inv
  change b ≫ t = e.inv at ht
  let j := t ≫ e.hom
  have hbj : b ≫ j = 𝟙 W := calc
    b ≫ j = (b ≫ t) ≫ e.hom := (Category.assoc b t e.hom).symm
    _ = e.inv ≫ e.hom := congrArg (fun z ↦ z ≫ e.hom) ht
    _ = 𝟙 W := e.inv_hom_id
  have hjb : j ≫ b = 𝟙 (B.obj N) := (test N).injective (by
    change b ≫ (j ≫ b) = b ≫ 𝟙 (B.obj N)
    calc
      _ = (b ≫ j) ≫ b := (Category.assoc b j b).symm
      _ = (𝟙 W) ≫ b := congrArg (fun z ↦ z ≫ b) hbj
      _ = b := Category.id_comp b
      _ = b ≫ 𝟙 (B.obj N) := (Category.comp_id b).symm)
  exact ⟨⟨j, hbj, hjb⟩⟩

private lemma genericComparison_isIso (X : Scheme.{u}) [IsIntegral X]
    (M : X.Modules) [M.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U)
    (hx : genericPoint X ∈ U) :
    IsIso (sectionComparison (genericInclusion X)
      ((Scheme.Modules.pullbackPushforwardAdjunction (genericInclusion X)).unit.app M) U) := by
  let f := genericInclusion X
  have hSpec : Subsingleton (Spec X.functionField) :=
    ⟨fun y z ↦ Subsingleton.elim (α := PrimeSpectrum X.functionField) y z⟩
  have hV : f ⁻¹ᵁ U = ⊤ := by
    refine top_unique (fun y _ ↦ ?_)
    change f y ∈ U
    rw [Subsingleton.elim (α := Spec X.functionField) y
      (IsLocalRing.closedPoint X.functionField)]
    exact (Scheme.fromSpecStalk_closedPoint (x := genericPoint X)).symm ▸ hx
  have h (Q : (Spec X.functionField).Modules) :
      Function.Bijective (fun q : M ⟶ (Scheme.Modules.pushforward f).obj Q ↦
        (evalAt X U).map q) := by
    have hf : f = Spec.map (X.presheaf.germ U (genericPoint X) hx) ≫ hU.fromSpec :=
      (hU.fromSpecStalk_eq_fromSpecStalk hx).symm
    rw [hf]
    apply evalAtComp_bijective _ hU.fromSpec _ M Q U hU.fromSpec_preimage_self
    rw [hU.fromSpec_preimage_self, hU.fromSpec.image_top_eq_opensRange, hU.opensRange_fromSpec]
  have hb := isIso_extendedComparison X.functionField f M U hV h
  change IsIso ((tensorSwap f M U).hom ≫ (ModuleCat.restrictScalars (scalars f U)).map
    (extendedComparison f ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) U))
  have := (ModuleCat.restrictScalars (scalars f U)).map_isIso
    (extendedComparison f ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) U)
  infer_instance

/-- Isomorphisms on the nonempty affine opens give local injectivity and local surjectivity. -/
private lemma isIso_sheafificationMap_of_affine {P Q : X.PresheafOfModules} [IsIntegral X]
    (p : P ⟶ Q)
    (hp : ∀ (U : X.Opens), IsAffineOpen U → genericPoint X ∈ U → IsIso (p.app (op U))) :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map p) := by
  let F := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  let J := Opens.grothendieckTopology X
  have b (U : X.Opens) (x : X) (hx : x ∈ U) :
      ∃ (V : X.Opens) (j : V ⟶ U), x ∈ V ∧ IsIso ((F.map p).app (op V)) := by
    obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    have hη : genericPoint X ∈ V := (genericPoint_specializes x).mem_open V.isOpen hxV
    have := hp V hV hη
    exact ⟨V, homOfLE hVU, hxV, inferInstanceAs
      (IsIso ((forget₂ _ AddCommGrpCat).map (p.app (op V))))⟩
  have h : J.W (F.map p) := by
    apply (J.W_iff_isLocallyBijective _).mpr
    constructor
    · constructor
      intro U s t hst x hx
      obtain ⟨V, j, hxV, hiso⟩ := b U.unop x hx
      refine ⟨V, j, ?_, hxV⟩
      apply (ConcreteCategory.bijective_of_isIso ((F.map p).app (op V))).injective
      change (F.map p).app (op V) ((F.obj P).map j.op s) =
        (F.map p).app (op V) ((F.obj P).map j.op t)
      exact (NatTrans.naturality_apply (F.map p) j.op s).trans
        ((congrArg (fun z ↦ (F.obj Q).map j.op z) hst).trans
          (NatTrans.naturality_apply (F.map p) j.op t).symm)
    · constructor
      intro U s x hx
      obtain ⟨V, j, hxV, hiso⟩ := b U x hx
      exact ⟨V, j, (ConcreteCategory.bijective_of_isIso ((F.map p).app (op V))).surjective _, hxV⟩
  change ((MorphismProperty.isomorphisms _).inverseImage
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj))) p
  rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
  exact h

private theorem projectionFormula (X : Scheme.{u}) [IsIntegral X] (M : X.Modules)
    [M.IsQuasicoherent] :
    Nonempty ((Scheme.Modules.pushforward (genericInclusion X)).obj
      ((Scheme.Modules.pullback (genericInclusion X)).obj M) ≅
      moduleTensor M (constantFunctionField X)) := by
  let f := genericInclusion X
  let N := (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj M)
  let a := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  let p := presheafComparison f a
  let L : X.PresheafOfModules ⥤ X.Modules := PresheafOfModules.sheafification
    (𝟙 X.ringCatSheaf.obj)
  have hp := isIso_sheafificationMap_of_affine p
    (fun U hU hx ↦ genericComparison_isIso X M U hU hx)
  let c : L.obj N.val ⟶ N :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit.app N
  have hc : IsIso c := (NatTrans.isIso_iff_isIso_app _).mp
    (by infer_instance : IsIso
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit) N
  exact ⟨(@asIso X.Modules _ _ _ (L.map p) hp ≪≫ @asIso X.Modules _ _ _ c hc).symm⟩

end OMA.S_mo_231793

theorem OMA.solution : type_of% @OMA.S_mo_231793.main :=
  OMA.S_mo_231793.projectionFormula
