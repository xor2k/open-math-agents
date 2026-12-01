import OMAStatements.S_mo_47195

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

namespace OMA.Mo47195

variable (R : Type) [CommRing R]

-- A finite set of nonzero denominators is inverted by inverting its product.
private abbrev Denominators := Finset {r : R // r ≠ 0}

private def denominator (i : Denominators R) : R := ∏ r ∈ i, r.val

private abbrev Away (i : Denominators R) := Localization.Away (denominator R i)

private def awayMap {i j : Denominators R} (f : i ⟶ j) : Away R i →+* Away R j :=
  IsLocalization.Away.lift (denominator R i) <|
    IsLocalization.Away.isUnit_of_dvd (S := Away R j) (denominator R j)
      (Finset.prod_dvd_prod_of_subset i j Subtype.val (leOfHom f))

@[simp] private lemma awayMap_comp {i j : Denominators R} (f : i ⟶ j) :
    (awayMap R f).comp (algebraMap R (Away R i)) = algebraMap R (Away R j) :=
  IsLocalization.Away.lift_comp _ _

variable [IsDomain R]

private lemma denominator_ne_zero (i : Denominators R) : denominator R i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun r _ ↦ r.property


private def toFraction (i : Denominators R) : Away R i →+* FractionRing R :=
  IsLocalization.Away.lift (g := algebraMap R (FractionRing R)) (denominator R i) <|
    isUnit_iff_ne_zero.mpr <| fun h ↦
      denominator_ne_zero R i ((IsFractionRing.injective R (FractionRing R)) (by simpa using h))

@[simp] private lemma toFraction_comp (i : Denominators R) :
    (toFraction R i).comp (algebraMap R (Away R i)) = algebraMap R (FractionRing R) :=
  IsLocalization.Away.lift_comp _ _

private abbrev ringDiagram : Denominators R ⥤ CommRingCat where
  obj i := CommRingCat.of (Away R i)
  map f := CommRingCat.ofHom (awayMap R f)
  map_id i := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (.powers (denominator R i))
    exact awayMap_comp R (𝟙 i)
  map_comp {i j k} f g := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (.powers (denominator R i))
    change (awayMap R (f ≫ g)).comp _ = ((awayMap R g).comp (awayMap R f)).comp _
    rw [RingHom.comp_assoc, awayMap_comp, awayMap_comp, awayMap_comp]

private abbrev fractionCocone : Cocone (ringDiagram R) where
  pt := CommRingCat.of (FractionRing R)
  ι.app i := CommRingCat.ofHom (toFraction R i)
  ι.naturality {i j} f := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (.powers (denominator R i))
    change ((toFraction R j).comp (awayMap R f)).comp _ = (toFraction R i).comp _
    rw [RingHom.comp_assoc, awayMap_comp, toFraction_comp, toFraction_comp]

private def coconeBase (c : Cocone (ringDiagram R)) : R →+* c.pt :=
  (c.ι.app ∅).hom.comp (algebraMap R (Away R ∅))

omit [IsDomain R] in
private lemma coconeBase_eq (c : Cocone (ringDiagram R)) (i : Denominators R) :
    (c.ι.app i).hom.comp (algebraMap R (Away R i)) = coconeBase R c := by
  have h := c.w (homOfLE (Finset.empty_subset i))
  have h' : (c.ι.app i).hom.comp (awayMap R (homOfLE (Finset.empty_subset i))) =
      (c.ι.app ∅).hom := congrArg CommRingCat.Hom.hom h
  unfold coconeBase
  rw [← h', RingHom.comp_assoc, awayMap_comp]

private lemma coconeBase_units (c : Cocone (ringDiagram R)) (r : nonZeroDivisors R) :
    IsUnit (coconeBase R c r) := by
  let i : Denominators R := {⟨r, mem_nonZeroDivisors_iff_ne_zero.mp r.property⟩}
  have hi : denominator R i = r := Finset.prod_singleton _ _
  rw [← coconeBase_eq R c i]
  exact ((IsLocalization.Away.isUnit_of_dvd (S := Away R i) (denominator R i) (dvd_of_eq hi.symm)).map
    (c.ι.app i).hom)

-- A cocone inverts every nonzero element at its singleton stage.
private def fractionIsColimit : IsColimit (fractionCocone R) where
  desc c := CommRingCat.ofHom (IsLocalization.lift (coconeBase_units R c))
  fac c i := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (.powers (denominator R i))
    change ((IsLocalization.lift (coconeBase_units R c)).comp (toFraction R i)).comp _ =
      (c.ι.app i).hom.comp _
    rw [RingHom.comp_assoc, toFraction_comp, IsLocalization.lift_comp, coconeBase_eq]
  uniq c m hm := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    change m.hom.comp (algebraMap R (FractionRing R)) =
      (IsLocalization.lift (coconeBase_units R c)).comp (algebraMap R (FractionRing R))
    rw [IsLocalization.lift_comp, ← toFraction_comp R ∅, ← RingHom.comp_assoc]
    exact congrArg (fun h : CommRingCat.of (Away R ∅) ⟶ c.pt ↦
      h.hom.comp (algebraMap R (Away R ∅))) (hm ∅)

private abbrev Stage := (Denominators R)ᵒᵖ

private abbrev baseScheme := Spec (CommRingCat.of R)

private abbrev baseDiagram : Stage R ⥤ Scheme :=
  (ringDiagram R).op ⋙ Scheme.Spec

private abbrev stageBase (i : Stage R) : (baseDiagram R).obj i ⟶ baseScheme R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Away R i.unop)))

private abbrev genericBase : Spec (CommRingCat.of (FractionRing R)) ⟶ baseScheme R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))

private abbrev baseCone : Cone (baseDiagram R) :=
  Scheme.Spec.mapCone (fractionCocone R).op

omit [IsDomain R] in
private lemma stageBase_naturality {i j : Stage R} (f : i ⟶ j) :
    (baseDiagram R).map f ≫ stageBase R j = stageBase R i := by
  change Spec.map (CommRingCat.ofHom (awayMap R f.unop)) ≫ stageBase R j = stageBase R i
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact awayMap_comp R f.unop

private lemma baseCone_comp (i : Stage R) :
    (baseCone R).π.app i ≫ stageBase R i = genericBase R := by
  change Spec.map (CommRingCat.ofHom (toFraction R i.unop)) ≫ stageBase R i = genericBase R
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact toFraction_comp R i.unop

section Pullback

variable {S X : Scheme} (x : X ⟶ S)

private def fiberMap {A B : Scheme} (a : A ⟶ S) (b : B ⟶ S) (u : A ⟶ B) (h : u ≫ b = a) :
    pullback x a ⟶ pullback x b :=
  pullback.lift (pullback.fst x a) (pullback.snd x a ≫ u) (by
    rw [Category.assoc, h, pullback.condition])

@[simp] private lemma fiberMap_fst {A B : Scheme}
    {a : A ⟶ S} {b : B ⟶ S} {u : A ⟶ B} (h : u ≫ b = a) :
    fiberMap x a b u h ≫ pullback.fst x b = pullback.fst x a := by
  exact pullback.lift_fst _ _ _

@[simp] private lemma fiberMap_snd {A B : Scheme}
    {a : A ⟶ S} {b : B ⟶ S} {u : A ⟶ B} (h : u ≫ b = a) :
    fiberMap x a b u h ≫ pullback.snd x b = pullback.snd x a ≫ u := by
  exact pullback.lift_snd _ _ _

@[simp] private lemma fiberMap_fst_assoc {A B Z : Scheme}
    {a : A ⟶ S} {b : B ⟶ S} {u : A ⟶ B} (h : u ≫ b = a) (k : X ⟶ Z) :
    fiberMap x a b u h ≫ pullback.fst x b ≫ k = pullback.fst x a ≫ k := by
  rw [← Category.assoc, fiberMap_fst]

@[simp] private lemma fiberMap_snd_assoc {A B Z : Scheme}
    {a : A ⟶ S} {b : B ⟶ S} {u : A ⟶ B} (h : u ≫ b = a) (k : B ⟶ Z) :
    fiberMap x a b u h ≫ pullback.snd x b ≫ k = pullback.snd x a ≫ u ≫ k := by
  rw [← Category.assoc, fiberMap_snd, Category.assoc]

private lemma fiberMap_isAffine {A B : Scheme}
    {a : A ⟶ S} {b : B ⟶ S} {u : A ⟶ B} (h : u ≫ b = a) [IsAffineHom u] :
    IsAffineHom (fiberMap x a b u h) := by
  have sq : IsPullback (pullback.snd x a) (fiberMap x a b u h) u (pullback.snd x b) :=
    IsPullback.of_bot (by simpa only [fiberMap_fst, h] using (IsPullback.of_hasPullback x a).flip)
      (fiberMap_snd x h).symm (IsPullback.of_hasPullback x b).flip
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) sq ‹IsAffineHom u›

end Pullback

variable {X : Scheme} (x : X ⟶ baseScheme R)

private abbrev fiberDiagram : Stage R ⥤ Scheme where
  obj i := pullback x (stageBase R i)
  map {i j} f := fiberMap x (stageBase R i) (stageBase R j) ((baseDiagram R).map f)
    (stageBase_naturality R f)
  map_id i := by
    apply pullback.hom_ext
    · simp
    · simp only [fiberMap_snd, Category.id_comp, Category.comp_id, (baseDiagram R).map_id]
  map_comp f g := by
    apply pullback.hom_ext
    · simp
    · simp only [fiberMap_snd, fiberMap_snd_assoc, Category.assoc, (baseDiagram R).map_comp]

private def fiberSnd : fiberDiagram R x ⟶ baseDiagram R where
  app i := pullback.snd x (stageBase R i)
  naturality _ _ f := fiberMap_snd x (stageBase_naturality R f)

private def fiberBase : fiberDiagram R x ⟶ (Functor.const (Stage R)).obj (baseScheme R) where
  app i := pullback.fst x (stageBase R i) ≫ x
  naturality _ _ f := by
    change _ ≫ (pullback.fst x _ ≫ x) = (pullback.fst x _ ≫ x) ≫ 𝟙 _
    rw [Category.comp_id, fiberMap_fst_assoc]

private abbrev fiberCone : Cone (fiberDiagram R x) where
  pt := pullback x (genericBase R)
  π.app i := fiberMap x (genericBase R) (stageBase R i) ((baseCone R).π.app i) (baseCone_comp R i)
  π.naturality i j f := by
    apply pullback.hom_ext
    · simp
    · simp only [Functor.const_obj_map, Category.assoc, fiberMap_snd,
        fiberMap_snd_assoc, (baseCone R).w f]
      exact Category.id_comp _

-- The first projection of a cone is determined at the empty stage.
private def fiberIsLimit : IsLimit (fiberCone R x) := by
  let q : IsLimit (baseCone R) := isLimitOfPreserves Scheme.Spec (fractionIsColimit R).op
  let sndCone (c : Cone (fiberDiagram R x)) : Cone (baseDiagram R) :=
    (Cone.postcompose (fiberSnd R x)).obj c
  let fstLeg (c : Cone (fiberDiagram R x)) : c.pt ⟶ X :=
    c.π.app (op ∅) ≫ pullback.fst x (stageBase R (op ∅))
  have fst_eq (c : Cone (fiberDiagram R x)) (i : Stage R) :
      fstLeg c = c.π.app i ≫ pullback.fst x (stageBase R i) := by
    let u : i ⟶ op ∅ := (homOfLE (Finset.empty_subset i.unop)).op
    change c.π.app (op ∅) ≫ pullback.fst x _ = _
    rw [← c.w u, Category.assoc]
    exact congrArg (c.π.app i ≫ ·) (fiberMap_fst x (stageBase_naturality R u))
  have snd_eq (c : Cone (fiberDiagram R x)) (i : Stage R) :
      q.lift (sndCone c) ≫ (baseCone R).π.app i =
        c.π.app i ≫ pullback.snd x (stageBase R i) :=
    q.fac (sndCone c) i
  have compat (c : Cone (fiberDiagram R x)) :
      fstLeg c ≫ x = q.lift (sndCone c) ≫ genericBase R := by
    rw [← baseCone_comp R (op ∅), ← Category.assoc, snd_eq, fst_eq c (op ∅),
      Category.assoc, Category.assoc, pullback.condition]
  refine { lift := fun c ↦ pullback.lift (fstLeg c) (q.lift (sndCone c)) (compat c)
           fac := ?_, uniq := ?_ }
  · intro c i
    apply pullback.hom_ext
    · rw [Category.assoc, fiberMap_fst, pullback.lift_fst, fst_eq]
    · rw [Category.assoc, fiberMap_snd, ← Category.assoc, pullback.lift_snd, snd_eq]
  · intro c m hm
    apply pullback.hom_ext
    · rw [pullback.lift_fst, fst_eq c (op ∅), ← hm, Category.assoc, fiberMap_fst]
    · rw [pullback.lift_snd]
      apply q.hom_ext
      intro i
      rw [snd_eq, ← hm i]
      simp only [Category.assoc, fiberMap_snd]

end OMA.Mo47195

open OMA.Mo47195 in
theorem OMA.solution : type_of% @OMA.S_mo_47195.main := by
  intro R _ _ _ X Y x y _ _ _ _ _ _ K toBase f hf
  have affine {i j : Stage R} (u : i ⟶ j) : IsAffineHom ((fiberDiagram R x).map u) := by
    have : IsAffineHom ((baseDiagram R).map u) := by
      change IsAffineHom (Spec.map (CommRingCat.ofHom (awayMap R u.unop)))
      infer_instance
    exact fiberMap_isAffine x (stageBase_naturality R u)
  have affineStage (i : Stage R) : IsAffine ((baseDiagram R).obj i) := by
    change IsAffine (Spec (CommRingCat.of (Away R i.unop)))
    infer_instance
  have compact (i : Stage R) : CompactSpace ((fiberDiagram R x).obj i) :=
    letI := affineStage i
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd x (stageBase R i))
  have quasiSeparated (i : Stage R) : QuasiSeparatedSpace ((fiberDiagram R x).obj i) :=
    letI := affineStage i
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd x (stageBase R i))
  have hbase : f ≫ pullback.fst y toBase ≫ y = pullback.fst x toBase ≫ x := by
    rw [pullback.condition, ← Category.assoc, hf, ← pullback.condition]
  -- Descend the composite to Y over the original base and then lift it to the base change.
  obtain ⟨i, g₀, hg₀, hgy⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
      (fiberDiagram R x) (fiberBase R x) y (fiberCone R x) (fiberIsLimit R x)
      (f ≫ pullback.fst y toBase) (by
        ext j
        change (fiberCone R x).π.app j ≫ pullback.fst x (stageBase R j) ≫ x =
          (f ≫ pullback.fst y toBase) ≫ y
        rw [fiberMap_fst_assoc, Category.assoc, hbase])
  let iX := (fiberCone R x).π.app i
  let iY := (fiberCone R y).π.app i
  have hgCondition : g₀ ≫ y = pullback.snd x (stageBase R i) ≫ stageBase R i :=
    hgy.trans pullback.condition
  let g := pullback.lift g₀ (pullback.snd x (stageBase R i)) hgCondition
  have hgf : g ≫ pullback.fst y (stageBase R i) = g₀ := pullback.lift_fst _ _ _
  have hgs : g ≫ pullback.snd y (stageBase R i) = pullback.snd x (stageBase R i) :=
    pullback.lift_snd _ _ _
  have hi := baseCone_comp R i
  refine ⟨denominator R i.unop, denominator_ne_zero R i.unop,
    toFraction R i.unop, toFraction_comp R i.unop, iX, iY, g,
    fiberMap_fst x hi, fiberMap_snd x hi, fiberMap_fst y hi, fiberMap_snd y hi, hgs, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hgf]
    change iX ≫ g₀ = f ≫ ((fiberCone R y).π.app i ≫ pullback.fst y (stageBase R i))
    rw [fiberMap_fst, hg₀]
  · rw [Category.assoc, Category.assoc, hgs]
    change (fiberCone R x).π.app i ≫ pullback.snd x (stageBase R i) =
      f ≫ ((fiberCone R y).π.app i ≫ pullback.snd y (stageBase R i))
    rw [fiberMap_snd, fiberMap_snd, ← Category.assoc, hf]
