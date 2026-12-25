import OMAStatements.S_mo_350310
import Mathlib

open CategoryTheory Limits AlgebraicGeometry OMA.S_mo_350310

namespace Aux350310

lemma exists_aut {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] (i : k →+* Ω) (t : Ω) (ht : ¬ i.IsIntegralElem t) :
    ∃ σ : Ω ≃+* Ω, (∀ c, i.IsIntegralElem c → σ c = c) ∧ σ t ≠ t := by
  letI := i.toAlgebra
  have hI : ∀ c, i.IsIntegralElem c ↔ IsIntegral k c := fun c => Iff.rfl
  let F := algebraicClosure k Ω
  have htF : Transcendental F t := by
    intro h
    apply ht
    rw [hI, ← isAlgebraic_iff_isIntegral]
    exact IsAlgebraic.restrictScalars k h
  have hs : AlgebraicIndepOn F id ({t} : Set Ω) := by
    have : AlgebraicIndependent F (fun _ : ({t} : Set Ω) => t) := by
      rw [algebraicIndependent_unique_type_iff]; exact htF
    convert this using 1
    ext ⟨x, hx⟩
    exact hx
  obtain ⟨s, hts, hs⟩ := exists_isTranscendenceBasis_superset hs
  have hts' : t ∈ s := hts rfl
  let φ : MvPolynomial s F ≃ₐ[F] MvPolynomial s F := by
    classical
    refine AlgEquiv.ofAlgHom (MvPolynomial.aeval fun x => MvPolynomial.X x + (if x.1 = t then 1 else 0))
      (MvPolynomial.aeval fun x => MvPolynomial.X x - (if x.1 = t then 1 else 0)) ?_ ?_ <;>
    · ext x
      by_cases h : x.1 = t <;> simp [h]
  let e := (hs.1.aevalEquiv.symm.trans φ).trans hs.1.aevalEquiv
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv, ?_, ?_⟩
  · intro c hc
    have hcF : c ∈ F := by
      rw [mem_algebraicClosure_iff, isAlgebraic_iff_isIntegral]; exact hc
    have h1 : c = algebraMap (Algebra.adjoin F (Set.range ((↑) : s → Ω))) Ω (algebraMap F _ ⟨c, hcF⟩) := rfl
    rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
    congr 1
    exact e.commutes _
  · have h1 : t = algebraMap (Algebra.adjoin F (Set.range ((↑) : s → Ω))) Ω (hs.1.aevalEquiv (MvPolynomial.X ⟨t, hts'⟩)) := by
      rw [hs.1.algebraMap_aevalEquiv]; simp
    have h2 : IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv t = t + 1 := by
      conv_lhs => rw [h1]
      rw [IsAlgClosure.equivOfEquiv_algebraMap]
      have : e.toRingEquiv (hs.1.aevalEquiv (MvPolynomial.X ⟨t, hts'⟩)) =
          hs.1.aevalEquiv (MvPolynomial.X ⟨t, hts'⟩ + 1) := by
        simp [e, φ]
      rw [this, hs.1.algebraMap_aevalEquiv]; simp
    rw [h2]; simp

lemma integralElem_transfer {X : Scheme.{0}} {Ω : Type} [Field Ω] (a b : Σ x : X, X.residueField x ⟶ .of Ω)
    (h : Spec.map a.2 ≫ X.fromSpecResidueField a.1 = Spec.map b.2 ≫ X.fromSpecResidueField b.1) (c : Ω)
    (hc : a.2.hom.IsIntegralElem c) : b.2.hom.IsIntegralElem c := by
  have : a = b := (Scheme.SpecToEquivOfField Ω X).symm.injective h
  subst this; exact hc

lemma integral_of_lqf {X Y : Scheme.{0}} (f : Y ⟶ X) [LocallyQuasiFinite f] (y : Y) :
    (f.residueFieldMap y).hom.IsIntegral := by
  have h : LocallyQuasiFinite (Spec.map (f.residueFieldMap y)) := by
    rw [← Scheme.Hom.asFiberHom_fiberToSpecResidueField]
    have h1 : LocallyQuasiFinite (f.asFiberHom y) := inferInstance
    have h2 : LocallyQuasiFinite (f.fiberToSpecResidueField (f y)) :=
      (inferInstance : LocallyQuasiFinite (pullback.snd f (X.fromSpecResidueField (f y))))
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)] at h
  algebraize [(f.residueFieldMap y).hom]
  have h' : Algebra.QuasiFinite (X.residueField (f y)) (Y.residueField y) := h
  have := (Algebra.QuasiFinite.iff_of_isArtinianRing).1 h'
  exact Algebra.IsIntegral.isIntegral

/-- an automorphism of the geometric point gives an isomorphism of fibre functors -/
noncomputable def fibIso {S : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] {s s' : Spec (.of Ω) ⟶ S}
    (e : Spec (.of Ω) ≅ Spec (.of Ω)) (h : e.hom ≫ s = s') : Fib s ≅ Fib s' :=
  Functor.isoWhiskerLeft (Scheme.Etale.forget S)
    (coyoneda.mapIso (Over.isoMk (f := Over.mk s') (g := Over.mk s) e h).op)

lemma fibIso_left {S : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] {s s' : Spec (.of Ω) ⟶ S}
    (e : Spec (.of Ω) ≅ Spec (.of Ω)) (h : e.hom ≫ s = s') (U : S.Etale) (t : (Fib s).obj U) :
    ((fibIso e h).hom.app U t).left = e.hom ≫ t.left := rfl

lemma image_eq {S : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] {s s' : Spec (.of Ω) ⟶ S}
    (h : Nonempty (Fib s ≅ Fib s')) : s default = s' default := by
  obtain ⟨i⟩ := h
  have key : ∀ {s s' : Spec (.of Ω) ⟶ S} (_ : Fib s ≅ Fib s') (U : S.Opens), s default ∈ U → s' default ∈ U := by
    intro s s' i U hU
    have hr : Set.range s ⊆ Set.range U.ι := by
      rintro _ ⟨a, rfl⟩
      rw [Subsingleton.elim a default]; simpa using hU
    have hoi : IsOpenImmersion U.ι := inferInstance
    let l := IsOpenImmersion.lift U.ι s hr
    have hl : l ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
    let t : (Fib s).obj (Scheme.Etale.mk U.ι) := Over.homMk l hl
    let t' := i.hom.app _ t
    let m : Spec (.of Ω) ⟶ (U : Scheme.{0}) := t'.left
    have h1 : m ≫ U.ι = s' := Over.w t'
    have h2 : s' default = U.ι (m default) := by rw [← h1]; rfl
    rw [h2]
    exact (m default).2
  apply Inseparable.eq
  rw [inseparable_iff_forall_isOpen]
  intro U hU
  exact ⟨key i ⟨U, hU⟩, key i.symm ⟨U, hU⟩⟩

lemma eq_of_image_eq {Y Z X : Scheme.{0}} (f : Y ⟶ X) {Ω : Type} [Field Ω] (w w' : Spec (.of Ω) ⟶ pullback f f)
    (h : w default = w' default) (hw : w ≫ pullback.fst f f = w ≫ pullback.snd f f) :
    w' ≫ pullback.fst f f = w' ≫ pullback.snd f f := by
  obtain ⟨⟨a, u⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω _).symm.surjective w
  obtain ⟨⟨a', u'⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω _).symm.surjective w'
  have : a = a' := by simpa [Scheme.SpecToEquivOfField] using h
  subst this
  simp only [Scheme.SpecToEquivOfField_symm_apply, Category.assoc] at hw ⊢
  have hfl : Flat (Spec.map u) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    algebraize [u.hom]
    exact (inferInstance : Module.Flat ((pullback f f).residueField a) Ω)
  have hsu : Surjective (Spec.map u) := by
    constructor
    intro x
    exact ⟨default, Subsingleton.elim _ _⟩
  have := Flat.epi_of_flat_of_surjective (Spec.map u)
  rw [cancel_epi] at hw
  rw [hw]

lemma lqf_of_etale {U X : Scheme.{0}} (g : U ⟶ X) [Etale g] : LocallyQuasiFinite g := by
  refine ⟨fun {W} hU V hV e => ?_⟩
  have h : (g.appLE W V e).hom.Etale := HasRingHomProperty.appLE @Etale g inferInstance ⟨_, hU⟩ ⟨_, hV⟩ e
  algebraize [(g.appLE W V e).hom]
  have h' : Algebra.Etale Γ(X, W) Γ(U, V) := h
  exact (inferInstance : Algebra.QuasiFinite Γ(X, W) Γ(U, V))

lemma fix_etale {U X : Scheme.{0}} (g : U ⟶ X) [Etale g] {Ω : Type} [Field Ω] (σ : Ω ≃+* Ω) (x : X)
    (i : X.residueField x ⟶ .of Ω) (hσ : ∀ c, i.hom.IsIntegralElem c → σ c = c) (t : Spec (.of Ω) ⟶ U)
    (ht : t ≫ g = Spec.map i ≫ X.fromSpecResidueField x) : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ t = t := by
  obtain ⟨⟨u0, u⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω _).symm.surjective t
  simp only [Scheme.SpecToEquivOfField_symm_apply] at ht ⊢
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext c
  refine hσ _ ?_
  have := lqf_of_etale g
  have hint := integral_of_lqf g u0 c
  refine integralElem_transfer ⟨g u0, g.residueFieldMap u0 ≫ u⟩ ⟨x, i⟩ ?_ _ ?_
  · rw [← ht]
    simp only [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  · obtain ⟨q, hq, h0⟩ := hint
    refine ⟨q, hq, ?_⟩
    have := congrArg u.hom h0
    rw [map_zero, Polynomial.hom_eval₂] at this
    exact this

lemma part1 {X Y : Scheme.{0}} (f : Y ⟶ X) (hf : ReflectsPoints f) (y : Y) : (f.residueFieldMap y).hom.IsIntegral := by
  by_contra hcon
  simp only [RingHom.IsIntegral, not_forall] at hcon
  obtain ⟨a, ha⟩ := hcon
  let Ω := AlgebraicClosure (Y.residueField y)
  let j : Y.residueField y ⟶ .of Ω := CommRingCat.ofHom (algebraMap (Y.residueField y) Ω)
  let i : X.residueField (f y) ⟶ .of Ω := f.residueFieldMap y ≫ j
  have hja : ¬ i.hom.IsIntegralElem (j.hom a) := by
    rintro ⟨p, hp, h⟩
    refine ha ⟨p, hp, ?_⟩
    apply (algebraMap (Y.residueField y) Ω).injective
    rw [map_zero, ← h, Polynomial.hom_eval₂]; rfl
  obtain ⟨σ, hσ, hσa⟩ := exists_aut i.hom (j.hom a) hja
  let e : Spec (.of Ω) ≅ Spec (.of Ω) := Scheme.Spec.mapIso (σ.toCommRingCatIso).op
  have he : e.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) := rfl
  let p : Spec (.of Ω) ⟶ Y := Spec.map j ≫ Y.fromSpecResidueField y
  have hpf : p ≫ f = Spec.map i ≫ X.fromSpecResidueField (f y) := by
    simp only [p, i, Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hef : e.hom ≫ p ≫ f = p ≫ f := by
    rw [hpf, he, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext c
    refine hσ _ ?_
    exact RingHom.isIntegralElem_map i.hom
  let w : Spec (.of Ω) ⟶ pullback f f := pullback.lift p p rfl
  let w' : Spec (.of Ω) ⟶ pullback f f := pullback.lift p (e.hom ≫ p) ((Category.assoc _ _ _).trans hef).symm
  have h1 : (Iso.refl (Spec (.of Ω))).hom ≫ (w ≫ pullback.fst f f) = w' ≫ pullback.fst f f := by
    rw [Iso.refl_hom, Category.id_comp]; exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  have h2 : e.hom ≫ (w ≫ pullback.snd f f) = w' ≫ pullback.snd f f :=
    (congrArg (e.hom ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _).symm
  have := hf Y f Ω w w' (fibIso _ h1) (fibIso _ h2) ?_
  · have h3 := eq_of_image_eq (Z := Y) f w w' (image_eq this)
      ((pullback.lift_fst _ _ _).trans (pullback.lift_snd _ _ _).symm)
    have h4 : p = e.hom ≫ p := 
      ((pullback.lift_fst _ _ _).symm.trans h3).trans (pullback.lift_snd _ _ _)
    have h5 : Spec.map j ≫ Y.fromSpecResidueField y =
        Spec.map (j ≫ CommRingCat.ofHom σ.toRingHom) ≫ Y.fromSpecResidueField y := by
      rw [Spec.map_comp, Category.assoc]; exact h4
    rw [cancel_mono, Spec.map_inj] at h5
    exact hσa (congrArg (fun g => g.hom a) h5).symm
  · intro U t k1 k2
    have e1 : pushIso f (fibIso _ h1) U t k1 = t := by
      refine (Category.assoc _ _ _).trans ((Category.id_comp _).trans (pullback.lift_fst _ _ _))
    have e2 : pushIso f (fibIso _ h2) U t k2 = e.hom ≫ t :=
      (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) (pullback.lift_fst _ _ _))
    rw [e1, e2]
    have k3 : t ≫ U.hom = p ≫ f := k1.trans (congrArg (· ≫ f) (pullback.lift_fst _ _ _))
    clear e1 e2 k1 k2
    have hU : Etale U.hom := U.prop
    exact (fix_etale (U := U.left) (X := X) U.hom σ (f y) i hσ t (k3.trans hpf)).symm

lemma residue_comp {A B C : Scheme.{0}} (u : A ⟶ B) (v : B ⟶ C) (z : A) :
    ((u ≫ v).residueFieldMap z).hom = (u.residueFieldMap z).hom.comp (v.residueFieldMap (u z)).hom :=
  congrArg (fun g => g.hom) (Scheme.residueFieldMap_comp u v z)

lemma maximal_of_integral {K S : Type} [Field K] [CommRing S] {L : Type} [Field L] (φ : K →+* S) (ev : S →+* L)
    (h : ∀ s, (ev.comp φ).IsIntegralElem (ev s)) : (RingHom.ker ev).IsMaximal := by
  algebraize [φ, ev, ev.comp φ]
  have : Algebra.IsIntegral K (S ⧸ RingHom.ker ev) := by
    constructor
    intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : IsIntegral K (algebraMap S L s) := h s
    have : IsIntegral K ((Ideal.kerLiftAlg (IsScalarTower.toAlgHom K S L)) (Ideal.Quotient.mk _ s)) := h1
    exact (isIntegral_algHom_iff _ (Ideal.kerLiftAlg_injective (IsScalarTower.toAlgHom K S L))).1 this
  have hp : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  exact Ideal.Quotient.maximal_of_isField _ (isField_of_isIntegral_of_isField' (Field.toIsField K))

noncomputable def ev (S : CommRingCat.{0}) (z : Spec S) : S ⟶ (Spec S).residueField z :=
  haveI : z.asIdeal.IsPrime := z.2
  CommRingCat.ofHom (algebraMap S z.asIdeal.ResidueField) ≫ (Scheme.Spec.residueFieldIso S z).inv

lemma ev_nat {K S : CommRingCat.{0}} (φ : K ⟶ S) (z : Spec S) :
    φ ≫ ev S z = ev K (Spec.map φ z) ≫ (Spec.map φ).residueFieldMap z := by
  have h1 : ∀ (S : CommRingCat.{0}) (z : Spec S), ev S z = (Scheme.ΓSpecIso S).inv ≫ (Spec S).Γevaluation z :=
    fun S z => Scheme.Spec.algebraMap_residueFieldIso_inv S z
  rw [h1, h1, Category.assoc, Scheme.Γevaluation_naturality, Scheme.ΓSpecIso_inv_naturality_assoc]

lemma ker_ev (S : CommRingCat.{0}) (z : Spec S) : RingHom.ker (ev S z).hom = z.asIdeal := by
  haveI : z.asIdeal.IsPrime := z.2
  ext s
  rw [RingHom.mem_ker]
  have h : (ev S z).hom s = (Scheme.Spec.residueFieldIso S z).inv.hom (algebraMap S z.asIdeal.ResidueField s) := rfl
  have hi : Function.Injective (Scheme.Spec.residueFieldIso S z).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.Spec.residueFieldIso S z).inv).1
  rw [h, map_eq_zero_iff _ hi, Ideal.algebraMap_residueField_eq_zero]

lemma ev_surj (K : Type) [Field K] (z : Spec (.of K)) : Function.Surjective (ev (.of K) z).hom := by
  have hm : z.asIdeal.IsMaximal := by
    rw [(Ideal.eq_bot_or_top z.asIdeal).resolve_right z.2.ne_top]; exact Ideal.bot_isMaximal
  haveI : z.asIdeal.IsPrime := z.2
  have h : Function.Surjective (algebraMap K z.asIdeal.ResidueField) := Ideal.algebraMap_residueField_surjective z.asIdeal
  exact (ConcreteCategory.bijective_of_isIso (Scheme.Spec.residueFieldIso (.of K) z).inv).2.comp h

lemma lqf_spec {K S : Type} [Field K] [CommRing S] (φ : K →+* S) (hφ : φ.FiniteType)
    (h : ∀ z : Spec (.of S), ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap z).hom.IsIntegral) : φ.QuasiFinite := by
  algebraize [φ]
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  have hd : Ring.KrullDimLE 0 S := by
    rw [Ring.krullDimLE_zero_iff]
    intro I hI
    let z : Spec (.of S) := ⟨I, hI⟩
    have hk := ker_ev (.of S) z
    change _ = I at hk
    rw [← hk]
    refine maximal_of_integral φ (ev (.of S) z).hom fun s => ?_
    have e1 : (ev (.of S) z).hom.comp φ = ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap z).hom.comp (ev (.of K) _).hom :=
      congrArg (fun g => g.hom) (ev_nat (CommRingCat.ofHom φ) z)
    rw [e1]
    exact RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ (ev_surj K _)) (h z) _
  have : IsArtinianRing S := isArtinianRing_iff_krullDimLE_zero.2 hd
  have : Module.Finite K S := (Module.finite_iff_isArtinianRing K S).2 this
  exact (inferInstance : Algebra.QuasiFinite K S)

lemma lqf_of_integral_field {K : Type} [Field K] {F : Scheme.{0}} (g : F ⟶ Spec (.of K)) [LocallyOfFiniteType g]
    (h : ∀ z : F, (g.residueFieldMap z).hom.IsIntegral) : LocallyQuasiFinite g := by
  haveI : IsZariskiLocalAtSource @LocallyQuasiFinite.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.QuasiFinite)
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyQuasiFinite) F.affineOpenCover.openCover).mpr fun i => ?_
  have hi : ∀ z, ((F.affineOpenCover.openCover.f i ≫ g).residueFieldMap z).hom.IsIntegral := by
    intro z
    rw [residue_comp]
    exact RingHom.IsIntegral.trans _ _ (h _) (RingHom.isIntegral_of_surjective _
      (ConcreteCategory.bijective_of_isIso ((F.affineOpenCover.openCover.f i).residueFieldMap z)).2)
  have hft : LocallyOfFiniteType (F.affineOpenCover.openCover.f i ≫ g) := inferInstance
  have key : ∀ (S : CommRingCat.{0}) (q : Spec S ⟶ Spec (.of K)), (∀ z, (q.residueFieldMap z).hom.IsIntegral) →
      LocallyOfFiniteType q → LocallyQuasiFinite q := by
    intro S q h1 h2
    obtain ⟨φ, rfl⟩ := Spec.map_surjective q
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h2
    rw [HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)]
    exact lqf_spec (S := S) φ.hom h2 h1
  exact key _ _ hi hft

lemma part2 {X Y : Scheme.{0}} (f : Y ⟶ X) [LocallyOfFiniteType f] (h : ∀ y, (f.residueFieldMap y).hom.IsIntegral) :
    LocallyQuasiFinite f := by
  refine .of_fiberToSpecResidueField f fun x => ?_
  have hft : LocallyOfFiniteType (f.fiberToSpecResidueField x) :=
    (inferInstance : LocallyOfFiniteType (pullback.snd f (X.fromSpecResidueField x)))
  refine lqf_of_integral_field (K := X.residueField x) (F := f.fiber x) (f.fiberToSpecResidueField x) fun z => ?_
  have h1 : ((f.fiberι x ≫ f).residueFieldMap z).hom.IsIntegral := by
    rw [residue_comp]
    refine RingHom.IsIntegral.trans _ _ (h _) (RingHom.isIntegral_of_surjective _ ?_)
    have h3 := Scheme.residue_residueFieldMap (f.fiberι x) z
    have h4 : Function.Surjective ((f.fiberι x).stalkMap z ≫ (f.fiber x).residue z) :=
      ((f.fiber x).residue_surjective z).comp ((f.fiberι x).stalkMap_surjective z)
    rw [← h3] at h4
    intro b
    obtain ⟨a, ha⟩ := h4 b
    rw [ConcreteCategory.comp_apply] at ha
    exact ⟨_, ha⟩
  have h2 : f.fiberι x ≫ f = f.fiberToSpecResidueField x ≫ X.fromSpecResidueField x := pullback.condition
  rw [h2, residue_comp] at h1
  exact RingHom.IsIntegral.tower_top _ _ h1

end Aux350310

theorem OMA.solution : type_of% @OMA.S_mo_350310.main := by
  intro X Y f hf
  refine ⟨Aux350310.part1 f hf, fun h => ?_⟩
  exact Aux350310.part2 f (Aux350310.part1 f hf)
