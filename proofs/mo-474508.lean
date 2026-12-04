import OMAStatements.S_mo_474508
open OMA.S_mo_474508
open CategoryTheory Limits Pretriangulated
open HomologicalComplex HomotopyCategory

universe u

namespace Counterexample474508

private abbrev K := ULift.{u} ℚ
private abbrev R := Polynomial K

private noncomputable instance residueModule : Module R K :=
  Module.compHom K Polynomial.constantCoeff

private noncomputable def mulX : R →ₗ[R] R where
  toFun p := Polynomial.X * p
  map_add' p q := mul_add _ _ _
  map_smul' a p := by simp [smul_eq_mul, mul_left_comm]

private noncomputable def residue : R →ₗ[R] K where
  toFun := Polynomial.constantCoeff
  map_add' := map_add _
  map_smul' a p := by
    change Polynomial.constantCoeff (a * p) =
      Polynomial.constantCoeff a * Polynomial.constantCoeff p
    exact map_mul _ _ _

private lemma residueFinite : Module.Finite R K :=
  Module.Finite.of_surjective residue Polynomial.constantCoeff_surjective

private lemma mulX_injective : Function.Injective (mulX : R →ₗ[R] R) := by
  intro p q h
  exact mul_left_cancel₀ Polynomial.X_ne_zero h

private lemma exact_residue (p : R) (h : residue p = 0) : ∃ q, mulX q = p := by
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr (show p.coeff 0 = 0 from h)
  exact ⟨q, hq.symm⟩

private lemma torsion_projective (P : FGModuleCat R) [Module.Projective R P]
    (x : P) (hx : (Polynomial.X : R) • x = 0) : x = 0 := by
  obtain ⟨M, ha, hm, hf, i, s, hs⟩ :=
    (Module.Projective.iff_split (R := R) (P := P)).mp inferInstance
  let e := (Module.Free.chooseBasis R M).repr
  have he : e (i x) = 0 := by
    apply Finsupp.ext
    intro j
    have hh : (Polynomial.X : R) * e (i x) j = 0 := by
      have hh' : e (i ((Polynomial.X : R) • x)) j = e (i 0) j :=
        congrArg (fun y : P => e (i y) j) hx
      rw [i.map_smul, e.map_smul, i.map_zero, e.map_zero] at hh'
      exact hh'
    exact (mul_eq_zero.mp hh).resolve_left Polynomial.X_ne_zero
  have hz : i x = 0 := e.injective (by simpa using he)
  have := LinearMap.congr_fun hs x
  simpa [hz] using this.symm

private noncomputable def torsionFunctor : FGModuleCat R ⥤ Type u where
  obj M := { x : M // (Polynomial.X : R) • x = 0 }
  map f := TypeCat.ofHom fun x => ⟨f.hom x, by
    change (Polynomial.X : R) • f.hom x = 0
    rw [← map_smul, x.property, map_zero]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def stableTorsion : Stable R ⥤ Type u :=
  CategoryTheory.Quotient.lift (stableRel R) torsionFunctor (by
    intro M N f g h
    obtain ⟨P, hp, a, b, hab⟩ := h
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    have hz : a.hom x.val = 0 :=
      torsion_projective P _ (by rw [← map_smul, x.property, map_zero])
    have hv := congrArg (fun j : M ⟶ N => j.hom x.val) hab
    change f.hom x.val - g.hom x.val = b.hom (a.hom x.val) at hv
    change f.hom x.val = g.hom x.val
    exact sub_eq_zero.mp (by simpa only [hz, map_zero] using hv))

private noncomputable def residueFG : FGModuleCat R :=
  ⟨ModuleCat.of R K, (ModuleCat.isFG_iff _).mpr residueFinite⟩

private lemma stable_ne :
    (CategoryTheory.Quotient.functor (stableRel R)).map (𝟙 residueFG) ≠
    (CategoryTheory.Quotient.functor (stableRel R)).map (0 : residueFG ⟶ residueFG) := by
  intro h
  have h' := congrArg (fun f => stableTorsion.map f) h
  have ht : (Polynomial.X : R) • (1 : K) = 0 := by
    change Polynomial.constantCoeff Polynomial.X * 1 = 0
    simp
  let x : torsionFunctor.obj residueFG := ⟨(1 : K), ht⟩
  have hval := congrArg (fun f => (f x).val) h'
  change (1 : K) = 0 at hval
  exact one_ne_zero hval

private abbrev MC (A : Type u) [Ring A] := ModuleCat.{u} A
private abbrev CC (A : Type u) [Ring A] := CochainComplex (MC A) ℤ
private noncomputable abbrev st (A : Type u) [Ring A] :=
  HomologicalComplex.single (MC A) (ComplexShape.up ℤ) 0
private abbrev q (A : Type u) [Ring A] :=
  HomotopyCategory.quotient (MC A) (ComplexShape.up ℤ)

private lemma stalk_bounded {A : Type u} [Ring A] (M : MC A)
    [Module.Finite A M] : bounded A ((q A).obj ((st A).obj M)) := by
  refine ⟨fun i => ?_, 0, 0, fun i hi => ?_⟩
  · change Module.Finite A (((st A).obj M).X i : Type u)
    by_cases h : i = 0
    · subst i
      exact (Module.Finite.equiv_iff
        (singleObjXSelf (ComplexShape.up ℤ) 0 M).toLinearEquiv).2 inferInstance
    · have : Subsingleton (((st A).obj M).X i : Type u) :=
        ModuleCat.isZero_iff_subsingleton.mp
          (isZero_single_obj_X (ComplexShape.up ℤ) 0 M i h)
      infer_instance
  · exact isZero_single_obj_X (ComplexShape.up ℤ) 0 M i (by omega)

private lemma stalk_projective {A : Type u} [Ring A] (M : MC A)
    [Module.Projective A M] : termwiseProjective A ((q A).obj ((st A).obj M)) := by
  intro i
  change Module.Projective A (((st A).obj M).X i : Type u)
  by_cases h : i = 0
  · subst i
    exact Module.Projective.of_equiv
      (singleObjXSelf (ComplexShape.up ℤ) 0 M).toLinearEquiv.symm
  · have : Subsingleton (((st A).obj M).X i : Type u) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 M i h)
    infer_instance

private lemma cone_bounded {A : Type u} [Ring A] {X Y : CC A} (f : X ⟶ Y)
    (hx : bounded A ((q A).obj X)) (hy : bounded A ((q A).obj Y)) :
    bounded A ((q A).obj (CochainComplex.mappingCone f)) := by
  obtain ⟨hxf, lx, ux, hbX⟩ := hx
  obtain ⟨hyf, ly, uy, hbY⟩ := hy
  let C := CochainComplex.mappingCone f
  let incX (i : ℤ) : X.X (i + 1) ⟶ C.X i := (CochainComplex.mappingCone.inl f).v _ _ (by omega)
  let incY (i : ℤ) : Y.X i ⟶ C.X i := (CochainComplex.mappingCone.inr f).f i
  let prX (i : ℤ) : C.X i ⟶ X.X (i + 1) := (CochainComplex.mappingCone.fst f).1.v _ _ rfl
  let prY (i : ℤ) : C.X i ⟶ Y.X i := (CochainComplex.mappingCone.snd f).v _ _ (by omega)
  have he (i : ℤ) : prX i ≫ incX i + prY i ≫ incY i = 𝟙 (C.X i) :=
    CochainComplex.mappingCone.id_X f i (i + 1) rfl
  refine ⟨fun i => ?_, min (lx - 1) ly, max (ux - 1) uy, fun i hi => ?_⟩
  · change Module.Finite A (C.X i : Type u)
    have : Module.Finite A (X.X (i + 1) : Type u) := hxf _
    have : Module.Finite A (Y.X i : Type u) := hyf _
    apply Module.Finite.of_surjective ((incX i).hom.coprod (incY i).hom)
    intro z
    refine ⟨((prX i) z, (prY i) z), ?_⟩
    exact congrArg (fun g : C.X i ⟶ C.X i => g z) (he i)
  · change IsZero (C.X i)
    have hX : IsZero (X.X (i + 1)) := hbX _ (by omega)
    have hY : IsZero (Y.X i) := hbY _ (by omega)
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← he i, hX.eq_of_tgt (prX i) 0, hY.eq_of_tgt (prY i) 0]
    simp

private lemma killed_cone {A : Type u} [Ring A] {X Y : CC A} (f : X ⟶ Y)
    (hx : killed A ((q A).obj X)) (hy : killed A ((q A).obj Y)) :
    killed A ((q A).obj (CochainComplex.mappingCone f)) := by
  intro P hP hI hle
  let T := CochainComplex.mappingCone.triangleh f
  have hd := mappingCone_triangleh_distinguished f
  refine P.ext_of_isTriangulatedClosed₂ T.rotate
    ((rotate_distinguished_triangle T).mp hd) (hy P hP hI hle) ?_
  have h := hx P hP hI hle
  change P ((shiftFunctor _ (1 : ℤ)).obj ((q A).obj X))
  exact (P.prop_shift_iff_of_isStableUnderShift _ (1 : ℤ)).mpr h

private lemma killed_target {A : Type u} [Ring A] {X Y : CC A} (f : X ⟶ Y)
    (hx : bounded A ((q A).obj X)) (hy : bounded A ((q A).obj Y))
    (hk : killed A ((q A).obj X)) (hq : QuasiIso f) :
    killed A ((q A).obj Y) := by
  let T := CochainComplex.mappingCone.triangleh f
  have hd := mappingCone_triangleh_distinguished f
  have ha : acyclic A ((q A).obj (CochainComplex.mappingCone f)) := by
    apply ((acyclic A).trW_iff_of_distinguished T hd).mp
    change (acyclic A).trW ((q A).map f)
    rw [show acyclic A = _ from rfl, ← quasiIso_eq_trW_subcategoryAcyclic]
    exact (quotient_map_mem_quasiIso_iff f).mpr hq
  intro P hP hI hle
  exact P.ext_of_isTriangulatedClosed₂ T hd (hk P hP hI hle)
    (hle _ ⟨cone_bounded f hx hy, Or.inl ha⟩)

private noncomputable def residueSC : ShortComplex (CC R) :=
  ShortComplex.mk ((st R).map (ModuleCat.ofHom mulX)) ((st R).map (ModuleCat.ofHom residue))
    (by
      rw [← Functor.map_comp]
      have h : ModuleCat.ofHom mulX ≫ ModuleCat.ofHom residue = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro p
        change Polynomial.constantCoeff (Polynomial.X * p) = 0
        simp
      rw [h, Functor.map_zero])

private lemma residueSC_exact : residueSC.ShortExact := by
  apply (shortExact_iff_degreewise_shortExact _).mpr
  intro i
  let T := residueSC.map (HomologicalComplex.eval (MC R) (ComplexShape.up ℤ) i)
  by_cases hi : i = 0
  · subst i
    let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)
    let e' := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R K)
    have hf : T.f = e.hom ≫ ModuleCat.ofHom mulX ≫ e.inv :=
      single_map_f_self (ComplexShape.up ℤ) 0 (ModuleCat.ofHom mulX)
    have hg : T.g = e.hom ≫ ModuleCat.ofHom residue ≫ e'.inv :=
      single_map_f_self (ComplexShape.up ℤ) 0 (ModuleCat.ofHom residue)
    have hf' : Function.Injective (fun x : T.X₁ => T.f x) := by
      rw [hf]
      exact (ModuleCat.mono_iff_injective e.inv).mp inferInstance |>.comp
        (mulX_injective.comp ((ModuleCat.mono_iff_injective e.hom).mp inferInstance))
    have hg' : Function.Surjective (fun x : T.X₂ => T.g x) := by
      rw [hg]
      exact (ModuleCat.epi_iff_surjective e'.inv).mp inferInstance |>.comp
        (Polynomial.constantCoeff_surjective.comp
          ((ModuleCat.epi_iff_surjective e.hom).mp inferInstance))
    have : Mono T.f := (ModuleCat.mono_iff_injective _).mpr hf'
    have : Epi T.g := (ModuleCat.epi_iff_surjective _).mpr hg'
    refine ShortComplex.ShortExact.mk ((ShortComplex.moduleCat_exact_iff T).mpr ?_)
    intro x hx
    have hz : residue (e.hom x) = 0 := by
      apply (ModuleCat.mono_iff_injective e'.inv).mp inferInstance
      rw [map_zero]
      rw [hg] at hx
      exact hx
    obtain ⟨y, hy⟩ := exact_residue _ hz
    refine ⟨e.inv y, ?_⟩
    change T.f (e.inv y) = x
    rw [hf]
    change e.inv (mulX (e.hom (e.inv y))) = x
    have h₁ : e.hom (e.inv y) = y :=
      congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R => f y) e.inv_hom_id
    have h₂ : e.inv (e.hom x) = x :=
      congrArg (fun f : ((st R).obj (ModuleCat.of R R)).X 0 ⟶ ((st R).obj (ModuleCat.of R R)).X 0 => f x) e.hom_inv_id
    exact (congrArg (fun w : R => e.inv (mulX w)) h₁).trans
      ((congrArg (fun w : R => e.inv w) hy).trans h₂)
  · have h1 : IsZero T.X₁ :=
      isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R R) i hi
    have h2 : IsZero T.X₂ := h1
    have h3 : IsZero T.X₃ :=
      isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R K) i hi
    have : Mono T.f := ⟨fun _ _ _ => h1.eq_of_tgt _ _⟩
    have : Epi T.g := ⟨fun _ _ _ => h3.eq_of_src _ _⟩
    exact ShortComplex.ShortExact.mk (T.exact_of_isZero_X₂ h2)

private lemma residue_killed :
    killed R ((q R).obj ((st R).obj residueFG.obj)) := by
  have hp : killed R ((q R).obj ((st R).obj (ModuleCat.of R R))) := by
    intro P hP hI hle
    exact hle _ ⟨stalk_bounded _, Or.inr (stalk_projective _)⟩
  have : Module.Finite R K := residueFinite
  have hM : bounded R ((q R).obj ((st R).obj residueFG.obj)) :=
    stalk_bounded (ModuleCat.of R K)
  exact killed_target (CochainComplex.mappingCone.descShortComplex residueSC)
    (cone_bounded residueSC.f (stalk_bounded (ModuleCat.of R R))
      (stalk_bounded (ModuleCat.of R R)))
    hM (killed_cone residueSC.f hp hp)
    (CochainComplex.mappingCone.quasiIso_descShortComplex residueSC_exact)

private lemma stalk_maps_equal :
    (stalkToSingularity R).map (𝟙 residueFG) =
      (stalkToSingularity R).map (0 : residueFG ⟶ residueFG) := by
  let F := stalkToSingularity R
  let g : residueFG ⟶ residueFG := 0
  have hg : IsIso (F.map g) := by
    let L := (inverted R).Q
    let f := (st R).map ((ModuleCat.isFG R).ι.map g)
    unfold F stalkToSingularity
    dsimp only [Functor.comp_map]
    apply Localization.inverts L (inverted R)
    change (killed R).trW ((q R).map f)
    exact ObjectProperty.trW.mk (killed R) (mappingCone_triangleh_distinguished f)
      (killed_cone f residue_killed residue_killed)
  have hcomp : F.map (𝟙 residueFG) ≫ F.map g =
      F.map (0 : residueFG ⟶ residueFG) ≫ F.map g := by
    rw [← F.map_comp, ← F.map_comp]
    simp [g]
  have he := congrArg (fun f => f ≫ inv (F.map g)) hcomp
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using he

end Counterexample474508

open Counterexample474508

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474508.main) := by
  intro h
  obtain ⟨e, ⟨α⟩⟩ := h K R
  apply stable_ne
  apply e.functor.map_injective
  change (CategoryTheory.Quotient.functor (stableRel R) ⋙ e.functor).map (𝟙 residueFG) =
    (CategoryTheory.Quotient.functor (stableRel R) ⋙ e.functor).map (0 : residueFG ⟶ residueFG)
  rw [← NatIso.naturality_2 α, ← NatIso.naturality_2 α (0 : residueFG ⟶ residueFG),
    stalk_maps_equal]
