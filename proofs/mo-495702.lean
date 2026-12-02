import OMAStatements.S_mo_495702

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace OMA.ModuleEquivalence

variable {R S : Type} [Ring R] [Ring S]

private lemma compact_top_of_orderIso {A B : Type} [CompleteLattice A] [CompleteLattice B]
    (e : A ≃o B) (h : IsCompactElement (⊤ : A)) : IsCompactElement (⊤ : B) := by
  intro s u hs hd hu htu
  have hu' : IsLUB (e.symm '' s) (e.symm u) := e.symm.isLUB_image'.2 hu
  have hd' : DirectedOn (· ≤ ·) (e.symm '' s) := by
    rw [directedOn_image]
    exact hd.mono (fun _ _ hle => e.symm.monotone hle)
  obtain ⟨_, ⟨b, hb, rfl⟩, hle⟩ := h _ _ (hs.image e.symm) hd' hu' (by simpa using htu)
  exact ⟨b, hb, by simpa using e.monotone hle⟩

-- A module is finitely generated exactly when the top of its subobject lattice is compact.
private lemma finite_iff_of_equivalence (e : ModuleCat.{0} R ≌ ModuleCat.{0} S)
    (M : ModuleCat.{0} R) : Module.Finite R M ↔ Module.Finite S (e.functor.obj M) := by
  let E := (ModuleCat.subobjectModule M).symm.trans
    ((Subobject.lowerEquivalence (MonoOver.congr M e)).toOrderIso.trans
      (ModuleCat.subobjectModule (e.functor.obj M)))
  rw [Module.finite_def, Module.finite_def, Submodule.fg_iff_compact, Submodule.fg_iff_compact]
  exact ⟨compact_top_of_orderIso E, compact_top_of_orderIso E.symm⟩

private def restrictEquivalence (e : ModuleCat.{0} R ≌ ModuleCat.{0} S) :
    FGModuleCat.{0} R ≌ FGModuleCat.{0} S := by
  letI : (ModuleCat.isFG.{0} S).IsClosedUnderIsomorphisms :=
    ⟨fun i h => (Module.Finite.equiv_iff i.toLinearEquiv).1 h⟩
  apply e.congrFullSubcategory
  funext M
  exact propext (finite_iff_of_equivalence e M).symm

private abbrev inclusion (R : Type) [Ring R] : FGModuleCat.{0} R ⥤ ModuleCat.{0} R :=
  (ModuleCat.isFG R).ι

private lemma inclusion_preservesEpis : (inclusion R).PreservesEpimorphisms := by
  change (forget₂ (FGModuleCat.{0} R) (ModuleCat.{0} R)).PreservesEpimorphisms
  infer_instance

private lemma projective_fg_regular : Projective (FGModuleCat.of R R) := by
  have := inclusion_preservesEpis (R := R)
  have : Projective ((inclusion R).obj (FGModuleCat.of R R)) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R R)
  constructor
  intro X Y f g hg
  have : Epi ((inclusion R).map g) := inferInstance
  let f' := (inclusion R).map f
  let g' := (inclusion R).map g
  let l := Projective.factorThru f' g'
  exact ⟨(inclusion R).preimage l, (inclusion R).map_injective (by
    rw [Functor.map_comp, Functor.map_preimage]
    exact Projective.factorThru_comp f' g')⟩

private lemma exists_finite_free_epi (P : FGModuleCat.{0} R) :
    ∃ (n : ℕ) (g : FGModuleCat.of R (Fin n →₀ R) ⟶ P), Epi g := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R P
  let l := f.comp (Finsupp.linearEquivFunOnFinite R R (Fin n)).toLinearMap
  let g : FGModuleCat.of R (Fin n →₀ R) ⟶ P := (inclusion R).preimage (ModuleCat.ofHom l)
  refine ⟨n, g, Functor.epi_of_epi_map (inclusion R) (f := g) ?_⟩
  dsimp only [g]
  rw [Functor.map_preimage]
  exact (ModuleCat.epi_iff_surjective _).2 (hf.comp (LinearEquiv.surjective _))

private def regularCofan (R : Type) [Ring R] (I : Type) :
    Cofan (fun _ : I => ModuleCat.of R R) :=
  Cofan.mk (ModuleCat.of R (I →₀ R)) (fun i => ModuleCat.ofHom (Finsupp.lsingle i))

private def regularCofanIsColimit (R : Type) [Ring R] (I : Type) :
    IsColimit (regularCofan R I) := by
  refine Cofan.IsColimit.mk _ (fun s => ModuleCat.ofHom
    (Finsupp.linearCombination R fun i => s.inj i (1 : R))) ?_ ?_
  · intro s i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Finsupp.linearCombination R _ (Finsupp.single i x) = (s.inj i).hom x
    rw [Finsupp.linearCombination_single]
    simpa using ((s.inj i).hom.map_smul x (1 : R)).symm
  · intro s m hm
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro i x
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hm i)) x
    change m.hom (Finsupp.single i x) = (s.inj i).hom x at h
    change m.hom (Finsupp.single i x) = Finsupp.linearCombination R _ (Finsupp.single i x)
    rw [Finsupp.linearCombination_single, h]
    simpa using (s.inj i).hom.map_smul x (1 : R)

private lemma regular_finitelyPresentable (R : Type) [Ring R] :
    IsFinitelyPresentable.{0} (ModuleCat.of R R) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  let iso : coyoneda.obj (Opposite.op (ModuleCat.of R R)) ≅ forget (ModuleCat.{0} R) :=
    NatIso.ofComponents (fun M => (ModuleCat.homEquiv.trans
      (LinearMap.ringLmapEquivSelf R ℤ M).toEquiv).toIso) (by intros; rfl)
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso iso.symm⟩

private lemma finite_free_finitelyPresentable (R : Type) [Ring R] (n : ℕ) :
    IsFinitelyPresentable.{0} (ModuleCat.of R (Fin n →₀ R)) := by
  have : Fact (Cardinal.aleph0.{0}).IsRegular := Cardinal.fact_isRegular_aleph0
  have (j : Discrete (Fin n)) :
      IsFinitelyPresentable.{0} ((Discrete.functor fun _ : Fin n => ModuleCat.of R R).obj j) :=
    regular_finitelyPresentable R
  exact isCardinalPresentable_of_isColimit _ (regularCofanIsColimit R (Fin n)) Cardinal.aleph0
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)

-- As observed by Benjamin Steinberg, projective objects here split off finite free modules.
private lemma projective_and_finitelyPresentable (P : FGModuleCat.{0} R) [Projective P] :
    Projective P.obj ∧ IsFinitelyPresentable.{0} P.obj := by
  obtain ⟨n, g, hg⟩ := exists_finite_free_epi P
  let h := Projective.factorThru (𝟙 P) g
  let r : Retract P.obj (ModuleCat.of R (Fin n →₀ R)) :=
    ⟨(inclusion R).map h, (inclusion R).map g, by
      rw [← Functor.map_comp, Projective.factorThru_comp]
      exact (inclusion R).map_id P⟩
  have := finite_free_finitelyPresentable R n
  have : Fact (Cardinal.aleph0.{0}).IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨r.projective, r.isCardinalPresentable Cardinal.aleph0⟩

private lemma regular_isSeparator (R : Type) [Ring R] : IsSeparator (ModuleCat.of R R) := by
  apply (isSeparator_def _).2
  intro X Y f g h
  apply ModuleCat.hom_ext
  ext x
  have hh := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (h (ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)))) (1 : R)
  simpa using hh

-- Anderson and Fuller's Exercise 22.4 splits the regular target module off a finite
-- coproduct of copies of the image of the regular source module.
private lemma image_isSeparator (e : FGModuleCat.{0} R ≌ FGModuleCat.{0} S) :
    IsSeparator (e.functor.obj (FGModuleCat.of R R)).obj := by
  have := inclusion_preservesEpis (R := S)
  let F := e.functor ⋙ inclusion S
  let A := FGModuleCat.of R R
  let B := FGModuleCat.of S S
  obtain ⟨n, g, hg⟩ := exists_finite_free_epi (e.inverse.obj B)
  let X := FGModuleCat.of R (Fin n →₀ R)
  let p : F.obj X ⟶ ModuleCat.of S S := F.map g ≫ (inclusion S).map (e.counitIso.app B).hom
  have : Epi p := by dsimp only [p]; infer_instance
  have : Projective (ModuleCat.of S S) := ModuleCat.projective_of_categoryTheory_projective _
  let s := Projective.factorThru (𝟙 (ModuleCat.of S S)) p
  have hs : s ≫ p = 𝟙 _ := Projective.factorThru_comp _ _
  let j (i : Fin n) : A ⟶ X := FGModuleCat.ofHom (Finsupp.lsingle i)
  let c : Cofan (fun _ : Fin n => F.obj A) := Cofan.mk (F.obj X) (fun i => F.map (j i))
  have hc : IsColimit c := by
    have : PreservesColimitsOfShape (Discrete (Fin n)) (inclusion S) := by
      change PreservesColimitsOfShape _ (forget₂ (FGModuleCat S) (ModuleCat S))
      infer_instance
    refine isColimitCofanMkObjOfIsColimit F _ j ?_
    exact isColimitOfIsColimitCofanMkObj (inclusion R) _ j (regularCofanIsColimit R (Fin n))
  apply (isSeparator_def _).2
  intro U V f g h
  apply (regular_isSeparator S).def
  intro k
  have eq : p ≫ k ≫ f = p ≫ k ≫ g := by
    apply hc.hom_ext
    intro ⟨i⟩
    simpa only [c, Cofan.mk_ι_app, Category.assoc] using h (F.map (j i) ≫ p ≫ k)
  simpa only [← Category.assoc, hs, Category.id_comp] using congrArg (fun l => s ≫ l) eq

private def freeCover (M : ModuleCat.{0} R) : ModuleCat.of R (M →₀ R) ⟶ M :=
  ModuleCat.ofHom (Finsupp.linearCombination R id)

private lemma freeCover_epi (M : ModuleCat.{0} R) : Epi (freeCover M) :=
  (ModuleCat.epi_iff_surjective _).2 (Finsupp.linearCombination_id_surjective R M)

-- The essential image contains the regular module and is closed under the colimits
-- used to form free modules and their presentations.
private lemma coyoneda_essSurj (P : ModuleCat.{0} S) [Projective P]
    [IsFinitelyPresentable.{0} P] [(preadditiveCoyonedaObj P).Full]
    [(preadditiveCoyonedaObj P).Faithful] : (preadditiveCoyonedaObj P).EssSurj := by
  classical
  let K := (End P)ᵐᵒᵖ
  let H := preadditiveCoyonedaObj P
  have : PreservesFilteredColimits H := by
    constructor
    intro J _ _
    have : PreservesColimitsOfShape J (H ⋙ forget (ModuleCat.{0} K)) :=
      inferInstanceAs (PreservesColimitsOfShape J (coyoneda.obj (Opposite.op P)))
    exact preservesColimitsOfShape_of_reflects_of_preserves H (forget (ModuleCat.{0} K))
  have hK : H.essImage (ModuleCat.of K K) :=
    ⟨P, ⟨(Preadditive.homSelfLinearEquivEndMulOpposite P).toModuleIso⟩⟩
  have hFree (I : Type) : H.essImage (ModuleCat.of K (I →₀ K)) := by
    let Z := fun _ : I => ModuleCat.of K K
    have hZ : H.essImage (∐ Z) := by
      apply H.essImage.prop_of_isColimit
        (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone Z)
      intro s
      exact H.essImage.prop_of_isColimit (coproductIsCoproduct _) (fun _ => hK)
    exact H.essImage.prop_of_iso
      ((coproductIsCoproduct Z).coconePointUniqueUpToIso (regularCofanIsColimit K I)) hZ
  constructor
  intro M
  let q := freeCover M
  have : Epi q := freeCover_epi M
  have : Epi (freeCover (kernel q)) := freeCover_epi (kernel q)
  have hc := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel q)
  have hc' := isCokernelEpiComp hc (freeCover (kernel q)) rfl
  exact H.essImage.prop_of_isColimit hc' (by rintro (_ | _) <;> exact hFree _)

private def endEquivOfFullyFaithful {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D)
    [F.Additive] [F.Full] [F.Faithful] (X : C) : End X ≃+* End (F.obj X) where
  __ := (Functor.FullyFaithful.ofFullyFaithful F).mulEquivEnd X
  map_add' _ _ := F.map_add

-- The image of the regular module is a finitely generated projective generator.
-- The opposite of its endomorphism ring is the source ring.
private def extendEquivalence (e : FGModuleCat.{0} R ≌ FGModuleCat.{0} S) :
    ModuleCat.{0} R ≌ ModuleCat.{0} S := by
  let A := FGModuleCat.of R R
  let B := e.functor.obj A
  let P := B.obj
  letI : Projective B := (e.map_projective_iff A).2 projective_fg_regular
  letI : Projective P := (projective_and_finitelyPresentable B).1
  letI : IsFinitelyPresentable.{0} P := (projective_and_finitelyPresentable B).2
  have hsep : IsSeparator P := image_isSeparator e
  letI : (preadditiveCoyonedaObj P).Full := IsGrothendieckAbelian.GabrielPopescu.full P hsep
  letI : (preadditiveCoyonedaObj P).Faithful :=
    (isSeparator_iff_faithful_preadditiveCoyonedaObj P).1 hsep
  letI : (preadditiveCoyonedaObj P).EssSurj := coyoneda_essSurj P
  letI : (preadditiveCoyonedaObj P).IsEquivalence := { }
  letI : (inclusion R).Additive := ⟨by intros; rfl⟩
  letI : (inclusion S).Additive := ⟨by intros; rfl⟩
  letI : HasBinaryBiproducts (FGModuleCat.{0} R) := HasBinaryBiproducts.of_hasBinaryCoproducts
  letI : PreservesBinaryBiproducts e.functor :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  letI : e.functor.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let regularEnd :=
    (ModuleCat.endRingEquiv (ModuleCat.of R R)).trans (RingEquiv.moduleEndSelf R).symm
  let imageEnd := (endEquivOfFullyFaithful (inclusion R) A).symm.trans
    (endEquivOfFullyFaithful (e.functor ⋙ inclusion S) A)
  let r : R ≃+* (End P)ᵐᵒᵖ := (RingEquiv.opOp R).trans (regularEnd.symm.trans imageEnd).op
  exact (ModuleCat.restrictScalarsEquivalenceOfRingEquiv r.symm).trans
    (preadditiveCoyonedaObj P).asEquivalence.symm

end OMA.ModuleEquivalence

theorem OMA.solution : type_of% @OMA.S_mo_495702.main := by
  intro R S _ _
  constructor
  · rintro ⟨e⟩
    exact ⟨OMA.ModuleEquivalence.restrictEquivalence e⟩
  · rintro ⟨e⟩
    exact ⟨OMA.ModuleEquivalence.extendEquivalence e⟩
