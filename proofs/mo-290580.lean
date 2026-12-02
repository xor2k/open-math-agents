import OMAStatements.S_mo_290580

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Function CategoryTheory.MonObj

namespace OMA

universe u

noncomputable section

private abbrev copies (S : Scheme.{u}) (A : Type u) : A → Scheme.{u} := fun _ ↦ S

private abbrev constantScheme (S : Scheme.{u}) (A : Type u) : Over S :=
  Over.mk (Sigma.desc (f := copies S A) (fun _ ↦ 𝟙 S))

private abbrev inclusion (S : Scheme.{u}) {A : Type u} (a : A) :
    S ⟶ (constantScheme S A).left :=
  Sigma.ι (copies S A) a

@[simp] private lemma inclusion_comp (S : Scheme.{u}) {A : Type u} (a : A) :
    inclusion S a ≫ (constantScheme S A).hom = 𝟙 S :=
  Sigma.ι_desc _ _

private def label (S : Scheme.{u}) (A : Type u) (x : (constantScheme S A).left) : A :=
  ((sigmaMk (copies S A)).symm x).1

@[simp] private lemma label_inclusion (S : Scheme.{u}) {A : Type u} (a : A) (x : S) :
    label S A (inclusion S a x) = a := by
  unfold label
  rw [← sigmaMk_mk (copies S A), Homeomorph.symm_apply_apply]

private lemma mem_inclusion_iff (S : Scheme.{u}) {A : Type u} (a : A)
    (x : (constantScheme S A).left) : x ∈ (inclusion S a).opensRange ↔ label S A x = a := by
  change x ∈ Set.range (inclusion S a) ↔ _
  constructor
  · rintro ⟨y, rfl⟩
    exact label_inclusion S a y
  · obtain ⟨⟨b, y⟩, rfl⟩ := (sigmaMk (copies S A)).surjective x
    rw [sigmaMk_mk, label_inclusion]
    rintro rfl
    exact ⟨y, rfl⟩

private def labelMap (S : Scheme.{u}) (A : Type u) :
    LocallyConstant (constantScheme S A).left A :=
  ⟨label S A, IsLocallyConstant.iff_isOpen_fiber.mpr fun a ↦ by
    have h : (label S A) ⁻¹' {a} = ((inclusion S a).opensRange : Set (constantScheme S A).left) :=
      Set.ext fun x ↦ (mem_inclusion_iff S a x).symm
    rw [h]
    exact (inclusion S a).opensRange.2⟩

private def readLabel {S : Scheme.{u}} {A : Type u} {X : Over S}
    (g : X ⟶ constantScheme S A) : LocallyConstant X.left A :=
  (labelMap S A).comap ⟨g.left, g.left.continuous⟩

private def labelFiber {Z : Scheme.{u}} {A : Type u} (l : LocallyConstant Z A) (a : A) :
    Z.Opens := ⟨{x | l x = a}, l.isLocallyConstant.isOpen_fiber a⟩

private def labelFiberCofan {Z : Scheme.{u}} {A : Type u} (l : LocallyConstant Z A) :
    IsColimit (Cofan.mk Z (fun a ↦ (labelFiber l a).ι)) := by
  apply Nonempty.some
  apply nonempty_isColimit_cofanMk_of
  · simp only [Scheme.Opens.opensRange_ι]
    exact top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨l x, rfl⟩
  · simp only [Scheme.Opens.opensRange_ι]
    intro a b hab
    refine disjoint_iff_inf_le.mpr ?_
    intro x hx
    exact (hab (hx.1.symm.trans hx.2)).elim

private lemma restrict_to_label {S : Scheme.{u}} {A : Type u} {X : Over S}
    (g : X ⟶ constantScheme S A) (l : LocallyConstant X.left A) (hg : readLabel g = l)
    (a : A) : (labelFiber l a).ι ≫ g.left = (labelFiber l a).ι ≫ X.hom ≫ inclusion S a := by
  have hr : Set.range ((labelFiber l a).ι ≫ g.left) ⊆ Set.range (inclusion S a) := by
    rintro _ ⟨x, rfl⟩
    apply (mem_inclusion_iff S a _).mpr
    exact (congrArg (fun l' : LocallyConstant X.left A ↦ l' x.1) hg).trans x.2
  let h := IsOpenImmersion.lift (inclusion S a) ((labelFiber l a).ι ≫ g.left) hr
  have hh : h ≫ inclusion S a = (labelFiber l a).ι ≫ g.left := IsOpenImmersion.lift_fac ..
  have he : h = (labelFiber l a).ι ≫ X.hom := calc
    h = (h ≫ inclusion S a) ≫ (constantScheme S A).hom := by simp
    _ = (labelFiber l a).ι ≫ X.hom := by rw [hh, Category.assoc, Over.w]
  rw [← hh, he, Category.assoc]

private lemma readLabel_bijective (S : Scheme.{u}) (A : Type u) (X : Over S) :
    Function.Bijective (readLabel (S := S) (A := A) (X := X)) := by
  constructor
  · intro f g h
    apply Over.OverMorphism.ext
    refine Cofan.IsColimit.hom_ext (labelFiberCofan (readLabel f)) _ _ fun a ↦ ?_
    change (labelFiber (readLabel f) a).ι ≫ f.left = (labelFiber (readLabel f) a).ι ≫ g.left
    rw [restrict_to_label f _ rfl, restrict_to_label g _ h.symm]
  · intro l
    let m (a : A) := (labelFiber l a).ι ≫ X.hom ≫ inclusion S a
    let g := Cofan.IsColimit.desc (labelFiberCofan l) m
    have hg (a : A) : (labelFiber l a).ι ≫ g = m a :=
      Cofan.IsColimit.fac (labelFiberCofan l) m a
    have hw : g ≫ (constantScheme S A).hom = X.hom := by
      refine Cofan.IsColimit.hom_ext (labelFiberCofan l) _ _ fun a ↦ ?_
      change (labelFiber l a).ι ≫ (g ≫ (constantScheme S A).hom) = (labelFiber l a).ι ≫ X.hom
      rw [← Category.assoc, hg]
      simp [m]
    refine ⟨Over.homMk g hw, LocallyConstant.ext fun x ↦ ?_⟩
    change label S A (g x) = l x
    have hx : g x = inclusion S (l x) (X.hom x) :=
      congrArg (fun t : (labelFiber l (l x)).toScheme ⟶ _ ↦ t ⟨x, rfl⟩) (hg (l x))
    rw [hx, label_inclusion]

private def locallyConstantGrp (S : Scheme.{u}) (A : Type u) [CommGroup A] :
    (Over S)ᵒᵖ ⥤ CommGrpCat.{u} where
  obj X := CommGrpCat.of (LocallyConstant (unop X).left A)
  map f := CommGrpCat.ofHom (LocallyConstant.comapMonoidHom ⟨f.unop.left, f.unop.left.continuous⟩)
  map_id X := by ext l x; rfl
  map_comp f g := by ext l x; rfl

private def constantRepresentable (S : Scheme.{u}) (A : Type u) [CommGroup A] :
    (locallyConstantGrp S A ⋙ forget _).RepresentableBy (constantScheme S A) where
  homEquiv {X} := Equiv.ofBijective readLabel (readLabel_bijective S A X)
  homEquiv_comp f g := by
    apply LocallyConstant.ext
    intro x
    rfl

private instance constantGroup (S : Scheme.{u}) (A : Type u) [CommGroup A] :
    GrpObj (constantScheme S A) :=
  GrpObj.ofRepresentableBy _ (locallyConstantGrp S A ⋙ forget₂ CommGrpCat GrpCat)
    (constantRepresentable S A)

private instance constantComm (S : Scheme.{u}) (A : Type u) [CommGroup A] :
    IsCommMonObj (constantScheme S A) :=
  IsCommMonObj.ofRepresentableBy _ (locallyConstantGrp S A ⋙ forget₂ CommGrpCat CommMonCat)
    (constantRepresentable S A)

private def pointLabel {S : Scheme.{u}} {A : Type u} [CommGroup A] {X : Over S}
    (x : X.left) : (X ⟶ constantScheme S A) →* A :=
  (LocallyConstant.evalMonoidHom x).comp
    (((yonedaGrpObjIsoOfRepresentableBy (constantScheme S A)
      (locallyConstantGrp S A ⋙ forget₂ CommGrpCat GrpCat)
      (constantRepresentable S A)).hom.app (op X)).hom)

private lemma pointLabel_apply {S : Scheme.{u}} {A : Type u} [CommGroup A] {X : Over S}
    (x : X.left) (g : X ⟶ constantScheme S A) : pointLabel x g = label S A (g.left x) := rfl

private lemma pointLabel_surjective {S : Scheme.{u}} {A : Type u} [CommGroup A] {X : Over S}
    (x : X.left) : Function.Surjective (pointLabel (A := A) x) := by
  intro a
  refine ⟨Over.homMk (X.hom ≫ inclusion S a) (by simp), ?_⟩
  rw [pointLabel_apply]
  exact label_inclusion S a (X.hom x)

private lemma discrete_of_cover {Z : Scheme.{u}} (C : Z.OpenCover)
    (hC : ∀ i, Subsingleton ↥(C.X i)) : DiscreteTopology Z := by
  refine discreteTopology_iff_isOpen_singleton.mpr (fun x ↦ ?_)
  obtain ⟨i, y, rfl⟩ := C.exists_eq x
  have hr : Set.range (C.f i) = {C.f i y} := by
    have := hC i
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      rw [Subsingleton.elim w y]
      exact Set.mem_singleton _
    · rintro rfl
      exact ⟨y, rfl⟩
  rw [← hr]
  exact (C.f i).isOpenEmbedding.isOpen_range

private lemma constant_smooth (S : Scheme.{u}) (A : Type u) :
    Smooth (constantScheme S A).hom := by
  have : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Smooth.{u}) (Y := copies S A)
    (f := fun _ ↦ 𝟙 S) (fun _ ↦ inferInstanceAs (Smooth (𝟙 S)))

private lemma constant_separated (S : Scheme.{u}) [Subsingleton S] (A : Type u) :
    IsSeparated (constantScheme S A).hom := by
  let f := (constantScheme S A).hom
  let C := sigmaOpenCover (copies S A)
  let D := Scheme.Pullback.openCoverOfLeftRight C C f f
  have : DiscreteTopology ↥(pullback f f) := by
    apply discrete_of_cover D
    intro i
    change Subsingleton ↥(pullback (inclusion S i.1 ≫ f) (inclusion S i.2 ≫ f))
    rw [show inclusion S i.1 ≫ f = 𝟙 S from inclusion_comp S i.1,
      show inclusion S i.2 ≫ f = 𝟙 S from inclusion_comp S i.2]
    exact (pullback.fst (𝟙 S) (𝟙 S)).homeomorph.injective.subsingleton
  exact ⟨IsClosedImmersion.of_isPreimmersion _ (isClosed_discrete _)⟩

private instance stratumIso (S : Scheme.{u}) {A : Type u} (a : A) :
    IsIso ((inclusion S a).opensRange.ι ≫ (constantScheme S A).hom) := by
  let V := (inclusion S a).opensRange
  have hr : Set.range (inclusion S a) = Set.range V.ι := (Scheme.Opens.range_ι V).symm
  let e := IsOpenImmersion.isoOfRangeEq (inclusion S a) V.ι hr
  have he : e.hom ≫ V.ι = inclusion S a := IsOpenImmersion.isoOfRangeEq_hom_fac ..
  have : IsIso (e.hom ≫ (V.ι ≫ (constantScheme S A).hom)) := by
    rw [← Category.assoc, he, inclusion_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left e.hom _

open S_mo_290580 in
private lemma constant_stratification {k : Type u} [Field k] (A : Type u) [Countable A] :
    HasStratification (constantScheme (Spec (.of k)) A) := by
  let S := Spec (.of k)
  refine ⟨A, inferInstance, (fun a ↦ (inclusion S a).opensRange), ?_, ?_, ?_⟩
  · exact (sigmaOpenCover (copies S A)).iSup_opensRange
  · exact fun a b hab ↦ disjoint_opensRange_sigmaι (copies S A) a b hab
  · intro a
    let V := (inclusion S a).opensRange
    refine ⟨inferInstance, inferInstance, (fun _ ↦ ⊤), monotone_const, by simp, fun _ ↦ ?_⟩
    let f := (⊤ : V.toScheme.Opens).ι ≫ V.ι ≫ (constantScheme S A).hom
    have : IsIso (⊤ : V.toScheme.Opens).ι := by
      rw [← Scheme.topIso_hom]
      infer_instance
    exact ⟨0, Over.homMk f (Category.comp_id f), inferInstanceAs (IsImmersion f)⟩

open S_mo_290580 in
private lemma label_identity {k : Type u} [Field k] (A : Type u) [CommGroup A] :
    label (Spec (.of k)) A (identityPoint (constantScheme (Spec (.of k)) A)) = 1 := by
  let x : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
  change label _ A ((MonObj.one (X := constantScheme (Spec (.of k)) A)).left x) = 1
  rw [MonObj.one_eq_one]
  exact (pointLabel (A := A) x).map_one

private lemma rat_not_fg : ¬ Group.FG (Multiplicative ℚ) := by
  classical
  intro h
  obtain ⟨s, hs, hfin⟩ := Group.fg_iff.mp h
  let d := hfin.toFinset.lcm (fun q ↦ q.toAdd.den)
  have hd : d ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun x _ ↦ x.toAdd.den_ne_zero
  let H : Subgroup (Multiplicative ℚ) :=
    { carrier := {q | q.toAdd.den ∣ d}
      one_mem' := by change (0 : ℚ).den ∣ d; simp
      mul_mem' := fun {a b} ha hb ↦ (Rat.add_den_dvd_lcm a.toAdd b.toAdd).trans (Nat.lcm_dvd ha hb)
      inv_mem' := fun {a} ha ↦ by
        change a.toAdd.den ∣ d at ha
        change (-a.toAdd).den ∣ d
        simpa only [Rat.neg_den] using ha }
  have hH : Subgroup.closure s ≤ H := (Subgroup.closure_le (K := H)).mpr fun q hq ↦
    Finset.dvd_lcm (f := fun q ↦ q.toAdd.den) (hfin.mem_toFinset.mpr hq)
  let q := Multiplicative.ofAdd (((d + 1 : ℕ) : ℚ)⁻¹)
  have hq : q ∈ H := hH (by rw [hs]; exact Subgroup.mem_top q)
  change (((d + 1 : ℕ) : ℚ)⁻¹).den ∣ d at hq
  rw [Rat.inv_natCast_den_of_pos (Nat.succ_pos d)] at hq
  exact Nat.not_succ_le_self d (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hq)

open S_mo_290580 in
private lemma constant_refutes {k : Type u} [Field k]
    (h : ∀ (P : Over (Spec (.of k))) [GrpObj P] [IsCommMonObj P],
      Smooth P.hom → IsSeparated P.hom → LocallyOfFiniteType P.hom → HasStratification P →
      ∀ U : P.left.Opens, (U : Set P.left) = connectedComponent (identityPoint P) →
        LocallyOfFiniteType (U.ι ≫ P.hom) → QuasiCompact (U.ι ≫ P.hom) →
        HasProjectiveEmbedding (U.ι ≫ P.hom) → Group.FG (geometricComponentGroup P U)) : False := by
  let S := Spec (.of k)
  let A := ULift.{u} (Multiplicative ℚ)
  have : Countable (Multiplicative ℚ) := Multiplicative.toAdd.injective.countable
  have : Countable A := inferInstanceAs (Countable (ULift (Multiplicative ℚ)))
  let P := constantScheme S A
  let U := (inclusion S (1 : A)).opensRange
  have : DiscreteTopology P.left :=
    discrete_of_cover (sigmaOpenCover (copies S A)) (fun _ ↦ inferInstanceAs (Subsingleton S))
  have hU : (U : Set P.left) = connectedComponent (identityPoint P) := by
    rw [connectedComponent_eq_singleton]
    change Set.range (inclusion S (1 : A)) = {identityPoint P}
    obtain ⟨y, hy⟩ : identityPoint P ∈ Set.range (inclusion S (1 : A)) :=
      (mem_inclusion_iff S (1 : A) _).mpr (label_identity A)
    exact Set.range_eq_singleton fun z ↦ (congrArg (inclusion S (1 : A)) (Subsingleton.elim z y)).trans hy
  let f := U.ι ≫ P.hom
  have : IsIso f := stratumIso S (1 : A)
  have hproj : HasProjectiveEmbedding f :=
    ⟨0, Over.homMk f (Category.comp_id f), inferInstanceAs (IsClosedImmersion f)⟩
  have : Smooth P.hom := constant_smooth S A
  have : Group.FG (geometricComponentGroup P U) :=
    h P ‹Smooth P.hom› (constant_separated S A) inferInstance
      (constant_stratification A) U hU inferInstance inferInstance hproj
  let x : (geometricBase k).left := IsLocalRing.closedPoint (AlgebraicClosure k)
  let φ : GeometricPoints P →* A := pointLabel (X := geometricBase k) x
  let N := Subgroup.closure {g : GeometricPoints P | g.left x ∈ U}
  have hN : N ≤ φ.ker := by
    apply (Subgroup.closure_le (K := φ.ker)).mpr
    intro g hg
    change label S A (g.left x) = 1
    exact (mem_inclusion_iff S (1 : A) _).mp hg
  let ψ : geometricComponentGroup P U →* A := QuotientGroup.lift N φ hN
  have hψ : Function.Surjective ψ := by
    intro a
    obtain ⟨g, hg⟩ := pointLabel_surjective (A := A) (X := geometricBase k) x a
    exact ⟨QuotientGroup.mk g, (QuotientGroup.lift_mk' N hN g).trans hg⟩
  have : Group.FG A := Group.fg_of_surjective hψ
  let e : A ≃* Multiplicative ℚ := MulEquiv.ulift
  exact rat_not_fg (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective)

end
end OMA

open OMA OMA.S_mo_290580 in
/-- The constant group scheme of a countable abelian group gives a counterexample,
as observed by nfdc23 and R. van Dobben de Bruyn on MathOverflow 290580. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290580.main) := by
  intro h
  exact constant_refutes (h (ULift ℚ) (Or.inl (NumberField.of_ringEquiv ℚ _ ULift.ringEquiv.symm)))
