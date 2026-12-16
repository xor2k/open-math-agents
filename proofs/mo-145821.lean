import OMAStatements.S_mo_145821
open CategoryTheory AlgebraicGeometry GrothendieckTopology
universe u v
namespace EtaleHelpers
open Scheme Point.ofIsCofiltered Opposite
variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ S)

abbrev N := (Scheme.Etale.forget S ⋙ coyoneda.obj (op (Over.mk s))).Elements

noncomputable def diagram : N s ⥤ Scheme.{u} :=
  CategoryOfElements.π _ ⋙ Scheme.Etale.forget S ⋙ Over.forget S

instance : InitiallySmall.{u+1} (N s) := initiallySmall_of_essentiallySmall _

noncomputable def pt : Scheme.etaleTopology.{u}.Point.{u+1} :=
  Point.ofIsCofiltered.{u+1} (diagram s) (by
    intro X R hR U f
    obtain ⟨(𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) U.1.left), le⟩ := Scheme.exists_cover_of_mem_grothendieckTopology
      (Scheme.etaleTopology.pullback_stable f hR)
    let _ : JointlySurjective (precoverage (@Etale.{u})) :=
      Scheme.instJointlySurjectivePrecoverage
    let φ : Spec (.of Ω) ⟶ U.1.left := U.2.left
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (φ default)
    obtain ⟨l, hl, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (𝒰.f i) φ _ hy
    let V : S.Etale := MorphismProperty.Over.mk ⊤ (𝒰.f i ≫ U.1.hom) (by infer_instance)
    let t : Over.mk s ⟶ (Scheme.Etale.forget S).obj V :=
      Over.homMk l (by
        change l ≫ 𝒰.f i ≫ U.1.hom = s
        rw [← Category.assoc, hl]
        exact Over.w U.2)
    let W : N s := ⟨V, t⟩
    let q : W ⟶ U :=
      ⟨MorphismProperty.Over.homMk (𝒰.f i) rfl, by
        apply Over.OverMorphism.ext
        exact hl⟩
    exact ⟨_, 𝒰.f i ≫ f, le _ _ (Presieve.ofArrows.mk i), W, q, 𝟙 (𝒰.X i), Category.id_comp (𝒰.f i ≫ f)⟩)

lemma detect (R : Sieve S) (h : OMA.S_mo_145821.PointLifting R (pt s)) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ S), Etale g ∧ R g ∧ ∃ y : Y, g y = s default := by
  let T : S.Etale := MorphismProperty.Over.mk ⊤ (𝟙 S) (by infer_instance)
  let U : N s := ⟨T, Over.homMk s (Category.comp_id _)⟩
  let p := diagram s
  obtain ⟨Y, g, hg, y, hy⟩ := h (fiberMk.{u+1} (p := p) (U := U) (𝟙 S))
  change (fiber.{u+1} p).obj Y at y
  obtain ⟨V, f, rfl⟩ := fiberMk_jointly_surjective.{u+1} y
  change (fiber.{u+1} p).map g (fiberMk.{u+1} f) = fiberMk.{u+1} (p := p) (U := U) (𝟙 S) at hy
  rw [fiber_map_fiberMk] at hy
  let q : V ⟶ U :=
    ⟨MorphismProperty.Over.homMk V.1.hom (Category.comp_id _), by
      apply Over.OverMorphism.ext
      exact Over.w V.2⟩
  erw [← fiberMk_map_comp.{u+1} p q (𝟙 S), Category.comp_id] at hy
  obtain ⟨W, a, ha⟩ := exists_of_fiberMk_eq_fiberMk.{u+1} hy
  change p.map a ≫ f ≫ g = a.1.left ≫ V.1.hom at ha
  erw [MorphismProperty.Over.w, ← Category.assoc] at ha
  refine ⟨W.1.left, W.1.hom, W.1.prop, ?_, (W.2.left : Spec (.of Ω) ⟶ W.1.left) (default : ↥(Spec (.of Ω))), ?_⟩
  · rw [← ha]
    exact R.downward_closed hg _
  · exact congrArg (fun k : Spec (.of Ω) ⟶ S => k default) (Over.w W.2)

noncomputable def geom (X : Scheme.{u}) (x : X) :
    Spec (.of (AlgebraicClosure (X.residueField x))) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
    (AlgebraicClosure (X.residueField x)))) ≫ X.fromSpecResidueField x

lemma enough : Scheme.etaleTopology.{u}.HasEnoughPoints.{u+1} := by
  let F := fun z : Σ X : Scheme.{u}, ↥X => pt (geom z.1 z.2)
  constructor
  refine ⟨ObjectProperty.ofObj F, inferInstance, .mk' ?_⟩
  intro X R h
  have H (x : X) : ∃ (Y : Scheme.{u}) (g : Y ⟶ X), Etale g ∧ R g ∧ ∃ y : Y, g y = x := by
    have e := detect (geom X x) R (by
      intro t
      obtain ⟨Y, g, hg, y, e⟩ := h ⟨F ⟨X,x⟩, ObjectProperty.ofObj_apply F _⟩ t
      exact ⟨Y, g, hg, y, e⟩)
    unfold geom at e
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at e
    exact e
  choose Y g he hr hy using H
  let c := Scheme.Cover.mkOfCovers (P := @Etale) X Y g
    (fun x => ⟨x, hy x⟩) he
  refine Scheme.etaleTopology.superset_covering ?_ c.mem_grothendieckTopology
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact hr

lemma enoughOver (X : Scheme.{u}) : (Scheme.etaleTopology.over X).HasEnoughPoints.{u+1} := by
  obtain ⟨P, _, hP⟩ := enough.{u}.exists_objectProperty
  exact ⟨_, inferInstance, hP.over X⟩

end EtaleHelpers

theorem OMA.solution : type_of% @OMA.S_mo_145821.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact EtaleHelpers.enoughOver
  · intro C inst J hJ U S
    constructor
    · intro h A x
      obtain ⟨V, f, hf, y, e⟩ := A.jointly_surjective S h x
      exact ⟨V, f, hf, y, e⟩
    · intro h
      obtain ⟨P, _, hP⟩ := HasEnoughPoints.exists_objectProperty J
      obtain ⟨I, Y, f, rfl⟩ := S.exists_eq_ofArrows
      rw [hP.jointly_reflect_ofArrows_mem f]
      intro A x
      obtain ⟨V, _, ⟨_, p, _, ⟨i⟩, rfl⟩, y, rfl⟩ := h A.obj x
      refine ⟨i, A.obj.fiber.map p y, ?_⟩
      rw [Functor.map_comp]
      rfl
  · let S : Sieve (C := Type) Bool :=
      ⟨fun {_} f => ∀ x, f x = false, fun hf g x => hf (g x)⟩
    refine ⟨Type, inferInstance, ⊥, Bool, S, ?_, ?_, ?_⟩
    · exact ⟨pointsBot.{1} Type, inferInstance, isConservative_pointsBot.{1} Type⟩
    · intro h
      have e : S = ⊤ := h
      have bad : true = false := (Sieve.id_mem_iff_eq_top.mpr e) true
      contradiction
    · intro A h
      exact ⟨Bool, ↾(fun _ => false), fun _ => rfl, h⟩
