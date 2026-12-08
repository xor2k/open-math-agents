import OMAStatements.S_mo_476982

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_476982
open Opposite

universe u

namespace OMA_Helpers

variable (K : Type u) [Field K]

private noncomputable def originMap : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of K :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

private noncomputable def affineLineMap : CommRingCat.of K ⟶ CommRingCat.of (Polynomial K) :=
  CommRingCat.ofHom (algebraMap K (Polynomial K))

private theorem origin_comp :
    Spec.map (originMap K) ≫ Spec.map (affineLineMap K) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  change Polynomial.eval 0 (Polynomial.C a) = a
  exact Polynomial.eval_C

private theorem affineLine_variety : IsVariety (Spec.map (affineLineMap K)) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap K (Polynomial K)).FiniteType
  exact RingHom.finiteType_algebraMap.mpr inferInstance

private theorem origin_proper : IsProper (Spec.map (originMap K)) := by
  let _ : IsClosedImmersion (Spec.map (originMap K)) :=
    IsClosedImmersion.spec_of_surjective _ (Polynomial.eval_surjective 0)
  infer_instance

private theorem origin_not_flat : ¬ Flat (Spec.map (originMap K)) := by
  rw [Flat.SpecMap_iff]
  intro h
  let _ : Algebra (Polynomial K) K := (Polynomial.evalRingHom (0 : K)).toAlgebra
  let _ : Module.Flat (Polynomial K) K := h
  have hinj := (isRegular_iff_ne_zero.mpr (Polynomial.X_ne_zero (R := K))).smul_right_injective K
  have hz : (Polynomial.X : Polynomial K) • (1 : K) = (Polynomial.X : Polynomial K) • (0 : K) := by
    rw [Algebra.smul_def (Polynomial.X : Polynomial K) (1 : K), smul_zero, mul_one]
    exact Polynomial.eval_X
  exact one_ne_zero (hinj hz)

private noncomputable def structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

private noncomputable def doubleModule (X : Scheme.{u}) : X.Modules :=
  structureModule X ⊞ structureModule X

private theorem rankOne_impossible {R : Type u} [CommRing R] [Nontrivial R]
    (a b c d : ModuleCat.of R R ⟶ ModuleCat.of R R)
    (hac : a ≫ c = 𝟙 _) (hbc : b ≫ c = 0) (hbd : b ≫ d = 𝟙 _) : False := by
  have scalar (f : ModuleCat.of R R ⟶ ModuleCat.of R R) (x : R) :
      f x = x * f 1 := by
    simpa only [smul_eq_mul, mul_one] using f.hom.map_smul x (1 : R)
  have eval (p q : ModuleCat.of R R ⟶ ModuleCat.of R R) :
      (p ≫ q) (1 : R) = p 1 * q 1 := scalar q (p 1)
  have h1 : a 1 * c 1 = 1 := by rw [← eval, hac]; rfl
  have h2 : b 1 * c 1 = 0 := by rw [← eval, hbc]; rfl
  have h3 : b 1 * d 1 = 1 := by rw [← eval, hbd]; rfl
  have h4 : b 1 = 0 := calc
    b 1 = b 1 * (a 1 * c 1) := by rw [h1, mul_one]
    _ = a 1 * (b 1 * c 1) := by ac_rfl
    _ = 0 := by rw [h2, mul_zero]
  rw [h4, zero_mul] at h3
  exact zero_ne_one h3

private theorem no_iso_double {R : Type u} [CommRing R] [Nontrivial R]
    {C : Type*} [Category C] [Preadditive C] (F : C ⥤ ModuleCat.{u} R) [F.Additive]
    (M : C) [HasBinaryBiproduct M M]
    (i : F.obj M ≅ ModuleCat.of R R) (j : F.obj (M ⊞ M) ≅ ModuleCat.of R R) : False := by
  have h1 : F.map (biprod.inl : M ⟶ M ⊞ M) ≫ F.map biprod.fst = 𝟙 _ := by
    rw [← F.map_comp, biprod.inl_fst, F.map_id]
  have h2 : F.map (biprod.inr : M ⟶ M ⊞ M) ≫ F.map biprod.fst = 0 := by
    rw [← F.map_comp, biprod.inr_fst, F.map_zero]
  have h3 : F.map (biprod.inr : M ⟶ M ⊞ M) ≫ F.map biprod.snd = 𝟙 _ := by
    rw [← F.map_comp, biprod.inr_snd, F.map_id]
  refine rankOne_impossible (i.inv ≫ F.map biprod.inl ≫ j.hom) (i.inv ≫ F.map biprod.inr ≫ j.hom)
    (j.inv ≫ F.map biprod.fst ≫ i.hom) (j.inv ≫ F.map biprod.snd ≫ i.hom) ?_ ?_ ?_
  · simp [← Category.assoc (F.map biprod.inl) (F.map biprod.fst), h1]
  · simp [← Category.assoc (F.map biprod.inr) (F.map biprod.fst), h2]
  · simp [← Category.assoc (F.map biprod.inr) (F.map biprod.snd), h3]

private theorem doubleModule_not_line (X : Scheme.{u}) (x : X) :
    ¬ IsLineBundle (doubleModule X) := by
  intro h
  obtain ⟨U, hx, ⟨e⟩⟩ := h x
  let W : Scheme := ↑U
  let xW : W := ⟨x, hx⟩
  let _ : Nonempty (⊤ : W.Opens) := ⟨⟨xW, by trivial⟩⟩
  let R := W.presheaf.obj (op (⊤ : W.Opens))
  let _ : Nontrivial R := Scheme.component_nontrivial W ⊤
  let F : X.Modules ⥤ W.Modules := Scheme.Modules.restrictFunctor U.ι
  let _ : F.Additive :=
    Functor.additive_of_iso (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm
  let G : W.Modules ⥤ ModuleCat.{u} R :=
    SheafOfModules.evaluation W.ringCatSheaf (op (⊤ : W.Opens))
  let _ : G.Additive := by
    change ((SheafOfModules.forget W.ringCatSheaf) ⋙
      PresheafOfModules.evaluation _ (op (⊤ : W.Opens))).Additive
    infer_instance
  let H : X.Modules ⥤ ModuleCat.{u} R := F ⋙ G
  let _ : H.Additive := by
    change (F ⋙ G).Additive
    infer_instance
  exact no_iso_double H (structureModule X) (G.mapIso (Scheme.Modules.restrictUnitIso U.ι))
    (G.mapIso e)

private noncomputable def sitePullbackUnitIso
    {C D : Type u} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    [F.IsContinuous J K] [F.Final]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R)
    [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] :
    (SheafOfModules.pullback.{u} φ).obj (SheafOfModules.unit S) ≅ SheafOfModules.unit R :=
  asIso (SheafOfModules.pullbackObjUnitToUnit φ)

private noncomputable def pullbackUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (structureModule Y) ≅ structureModule X := by
  let _ : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  let P := TopologicalSpace.Opens.map f.base
  let _ : (TopologicalSpace.Opens.map f.base).Final := by
    constructor
    intro V
    let T : StructuredArrow V P :=
      StructuredArrow.mk (Y := (⊤ : Y.Opens)) (homOfLE (le_top : V ≤ ⊤))
    exact isConnected_of_isTerminal _ (IsTerminal.ofUniqueHom (Y := T)
      (fun A => StructuredArrow.homMk (homOfLE (le_top : A.right ≤ ⊤)) (Subsingleton.elim _ _))
      (fun _ m => StructuredArrow.hom_ext m _ (Subsingleton.elim _ _)))
  exact sitePullbackUnitIso (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom

private theorem splitSection {R : Type u} [Ring R] [Nontrivial R]
    {M N : ModuleCat.{u} R} (e : ModuleCat.of R R ≅ M)
    (a : M ⟶ N) (b : N ⟶ M) (h : a ≫ b = 𝟙 M) (hs : Subsingleton N) : False := by
  have ha (x : M) : b (a x) = x := congrArg (fun (g : M ⟶ M) => g x) h
  have he (r : R) : e.inv (e.hom r) = r := ModuleCat.inv_hom_apply e r
  have hz : a (e.hom (1 : R)) = a (e.hom (0 : R)) := hs.elim _ _
  have hx : e.hom (1 : R) = e.hom (0 : R) := by
    simpa only [ha] using congrArg (fun x : N => b x) hz
  exact one_ne_zero (by simpa only [he] using congrArg (fun x : M => e.inv x) hx)

private theorem sections_subsingleton {C : Type u} [Category C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] (S : Sheaf J AddCommGrpCat.{u})
    {T : C} (hT : IsTerminal T) (hs : Subsingleton (S.H 0)) :
    Subsingleton (S.obj.obj (op T)) :=
  (Sheaf.H.equiv₀ S hT).toEquiv.symm.injective.subsingleton

private theorem fiber_nonzero {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    ¬ Subsingleton (fiberCohomology f (doubleModule X) (f x) 0) := by
  intro hs
  let W := f.fiber (f x)
  let w : W := (f.fiberHomeo (f x)).symm ⟨x, by simp⟩
  let _ : Nonempty (⊤ : W.Opens) := ⟨⟨w, by trivial⟩⟩
  let R := W.presheaf.obj (op (⊤ : W.Opens))
  let _ : Nontrivial R := Scheme.component_nontrivial W ⊤
  let F : X.Modules ⥤ W.Modules := Scheme.Modules.pullback (f.fiberι (f x))
  let G : W.Modules ⥤ ModuleCat.{u} R :=
    SheafOfModules.evaluation W.ringCatSheaf (op (⊤ : W.Opens))
  let H := F ⋙ G
  let M := F.obj (doubleModule X)
  let S := underlyingAbelianSheaf M
  have hsub : Subsingleton (H.obj (doubleModule X)) :=
    sections_subsingleton S (isTerminalTop (α := W.Opens)) hs
  have hsplit : H.map (biprod.inl : structureModule X ⟶ doubleModule X) ≫
      H.map biprod.fst = 𝟙 _ := by
    rw [← H.map_comp, biprod.inl_fst, H.map_id]
  exact splitSection (R := R) (G.mapIso (pullbackUnitIso (f.fiberι (f x))).symm)
    (H.map biprod.inl) (H.map biprod.fst) hsplit hsub

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476982.main) := by
  intro h
  let K := ULift ℚ
  let X := Spec (CommRingCat.of K)
  let Y := Spec (CommRingCat.of (Polynomial K))
  let f : X ⟶ Y := Spec.map (originMap K)
  let pY : Y ⟶ X := Spec.map (affineLineMap K)
  let x : X := Classical.choice (inferInstance : Nonempty X)
  have hv : IsVariety (𝟙 X) := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  -- The left side of the equivalence is an implication with IsLineBundle as its premise.
  have e := h K X Y (𝟙 X) pY hv (affineLine_variety K) f (origin_comp K)
    (origin_proper K) (origin_not_flat K) (doubleModule X)
  exact fiber_nonzero f x (e.mp (fun hL => (doubleModule_not_line X x hL).elim) (f x) 0)
