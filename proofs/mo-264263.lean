import OMAStatements.S_mo_264263
open OMA.S_mo_264263
open CategoryTheory Limits AlgebraicGeometry
universe u

set_option maxHeartbeats 1500000 in
lemma projectiveClosed (k : Type u) [Field k] (n : ℕ) :
    UniversallyClosed (projectiveSpaceMap k n) := by
  classical
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  let c := constantInDegreeZero k n
  have : Algebra.FiniteType (grading k n 0) (MvPolynomial (Fin (n + 1)) k) := by
    refine ⟨⟨Finset.univ.image MvPolynomial.X, top_unique ?_⟩⟩
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ (c a)
    | add p q hp hq => exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (by simp))
  have hc : Function.Surjective c := by
    intro p
    have hp : MvPolynomial.IsHomogeneous p.1 0 := p.2
    exact ⟨MvPolynomial.constantCoeff p.1,
      Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (Nat.eq_zero_of_le_zero hp.totalDegree_le)).symm⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom c)) :=
    IsClosedImmersion.spec_of_surjective _ hc
  change UniversallyClosed (Proj.toSpecZero (grading k n) ≫ Spec.map (CommRingCat.ofHom c))
  infer_instance

lemma smooth_of_open_pullback {X Y X' Y' T T' : Scheme.{u}}
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (j : Y' ⟶ Y)
    (a : T ⟶ Y) (b : T' ⟶ Y') (s : T' ⟶ T)
    [IsOpenImmersion i] [Mono j] [IsIso s]
    (hi : g ≫ j = i ≫ f) (hs : s ≫ a = b ≫ j)
    [Smooth (pullback.snd f a)] : Smooth (pullback.snd g b) := by
  have hr : IsPullback s b a j := IsPullback.of_horiz_isIso_mono ⟨hs⟩
  have h := (IsPullback.of_hasPullback g b).flip.paste_horiz hr
  rw [hi] at h
  have hq := IsPullback.of_right' h (IsPullback.of_hasPullback f a).flip
  have : IsOpenImmersion _ :=
    MorphismProperty.of_isPullback hq.flip inferInstance
  have hsmooth : Smooth (pullback.snd g b ≫ s) := by
    rw [← (IsPullback.of_hasPullback f a).flip.lift_fst
      (pullback.snd g b ≫ s) (pullback.fst g b ≫ i)
      (by rw [h.w, Category.assoc])]
    infer_instance
  have : Smooth ((pullback.snd g b ≫ s) ≫ inv s) := inferInstance
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using this

lemma residue_map_iso_of_open {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (p : X) : IsIso (j.residueFieldMap p) :=
  inferInstance

set_option maxHeartbeats 1800000 in
lemma mem_locus_of_smooth_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [Flat f] (x : X)
    (h : Smooth (f.fiberToSpecResidueField (f x))) : x ∈ f.smoothLocus := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.is_open'.preimage f.continuous)
  let R := Y.presheaf.obj (Opposite.op U)
  let S := X.presheaf.obj (Opposite.op V)
  let r : R ⟶ S := f.appLE U V hVU
  let : Algebra R S := r.hom.toAlgebra
  have : Module.Flat R S := f.flat_appLE hU hV hVU
  have : Algebra.FinitePresentation R S := f.finitePresentation_appLE hU hV hVU
  let p : PrimeSpectrum R := hU.primeIdealOf ⟨f x, hVU hxV⟩
  let q : PrimeSpectrum S := hV.primeIdealOf ⟨x, hxV⟩
  have : p.asIdeal.IsPrime := p.isPrime
  have : q.asIdeal.IsPrime := q.isPrime
  have : q.asIdeal.LiesOver p.asIdeal :=
    ⟨(congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV)).symm⟩
  let g := Spec.map r
  let j := hU.fromSpec
  have hi : IsOpenImmersion hV.fromSpec := by
    unfold IsAffineOpen.fromSpec
    infer_instance
  have hj : IsOpenImmersion j := by
    unfold j IsAffineOpen.fromSpec
    infer_instance
  have hp : j p = f x := hU.fromSpec_primeIdealOf ⟨f x, hVU hxV⟩
  have hsmooth : Smooth (g.fiberToSpecResidueField p) := by
    have hjp : IsIso (j.residueFieldMap p) := residue_map_iso_of_open j p
    let s := Spec.map (j.residueFieldMap p)
    have hsi : IsIso s := by dsimp only [s]; infer_instance
    have h' : Smooth (f.fiberToSpecResidueField (j p)) := by rwa [hp]
    let : Smooth (pullback.snd f (Y.fromSpecResidueField (j p))) := h'
    exact smooth_of_open_pullback f g hV.fromSpec j
      (Y.fromSpecResidueField (j p)) ((Spec R).fromSpecResidueField p) s
      (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU)
      (j.SpecMap_residueFieldMap_fromSpecResidueField p)
  let m := Spec.map (CommRingCat.ofHom (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber S)))
  let e : Arrow.mk (g.fiberToSpecResidueField p) ≅ Arrow.mk m :=
    Spec.fiberToSpecResidueFieldIso R S p
  have hl : IsIso e.inv.left := (Arrow.leftFunc.mapIso e).isIso_inv
  have hr : IsIso e.hom.right := (Arrow.rightFunc.mapIso e).isIso_hom
  have hcomp : Smooth (e.inv.left ≫ g.fiberToSpecResidueField p ≫ e.hom.right) := inferInstance
  have hw : e.hom.left ≫ m = g.fiberToSpecResidueField p ≫ e.hom.right := e.hom.w
  have hid : e.inv.left ≫ e.hom.left = 𝟙 _ := (Arrow.leftFunc.mapIso e).inv_hom_id
  rw [← hw, ← Category.assoc, hid, Category.id_comp] at hcomp
  change Smooth (Spec.map _) at hcomp
  have hring := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hcomp
  have : Algebra.FormallySmooth p.asIdeal.ResidueField (p.asIdeal.Fiber S) :=
    (RingHom.smooth_algebraMap.mp hring).1
  apply Scheme.Hom.mem_smoothLocus.mpr
  apply (formallySmooth_stalkMap_iff U hU V hV hVU hxV).mpr
  exact Algebra.IsSmoothAt.of_formallySmooth_fiber p.asIdeal q.asIdeal

set_option maxHeartbeats 1000000 in
lemma smooth_of_range_in_locus {X Y T : Scheme.{u}} (f : X ⟶ Y) (a : T ⟶ Y)
    [LocallyOfFinitePresentation f]
    (h : Set.range (pullback.fst f a) ⊆ f.smoothLocus) :
    Smooth (pullback.snd f a) := by
  let W := f.smoothLocus
  let g := W.ι ≫ f
  have hg : Smooth g := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    ext x
    exact iff_of_true x.property trivial
  have hW : Set.range (pullback.fst f a) ⊆ W.ι.opensRange := by simpa [W] using h
  let l := IsOpenImmersion.lift W.ι (pullback.fst f a) hW
  have hl : l ≫ W.ι = pullback.fst f a := IsOpenImmersion.lift_fac _ _ _
  have hp : IsPullback l (pullback.snd f a) g a := by
    apply IsPullback.mk'
    · simpa only [g, ← Category.assoc, hl] using pullback.condition (f := f) (g := a)
    · intro T m n h₁ h₂
      apply pullback.hom_ext _ h₂
      simpa only [Category.assoc, hl] using congrArg (fun m => m ≫ W.ι) h₁
    · intro T m n hw
      have hw' : (m ≫ W.ι) ≫ f = n ≫ a := by simpa only [g, Category.assoc] using hw
      refine ⟨pullback.lift (f := f) (g := a) (m ≫ W.ι) n hw', ?_, ?_⟩
      · apply (cancel_mono W.ι).mp
        simp only [Category.assoc, hl, pullback.lift_fst]
      · exact pullback.lift_snd _ _ _
  exact MorphismProperty.of_isPullback hp hg

set_option maxHeartbeats 1000000 in
lemma smooth_rational_to_fiber {X Y : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Y) (a : Spec (.of k) ⟶ Y) (b : Y ⟶ Spec (.of k))
    (ha : a ≫ b = 𝟙 _) [Smooth (pullback.snd f a)] :
    Smooth (f.fiberToSpecResidueField (a (IsLocalRing.closedPoint k))) := by
  let y := a (IsLocalRing.closedPoint k)
  let t := Y.fromSpecResidueField y
  let r := Y.descResidueField (Scheme.stalkClosedPointTo a)
  have he : Spec.map r ≫ t = a :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k Y a
  let d := Spec.preimage (t ≫ b)
  have hd : d ≫ r = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id, ← Category.assoc, he, ha]
  have hm : Mono r := ConcreteCategory.mono_of_injective r r.hom.injective
  have hr : IsIso r := by
    refine ⟨⟨d, ?_, hd⟩⟩
    apply (cancel_mono r).mp
    simp [Category.assoc, hd]
  have hs : IsIso (Spec.map r) := inferInstance
  exact smooth_of_open_pullback f f (𝟙 X) (𝟙 Y) a t (inv (Spec.map r))
    (by simp) (by rw [← he]; simp)

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_264263.main := by
  classical
  intro k _ _ X _ x _ hx H
  obtain ⟨n, i, hi, hix⟩ := hx
  have hπ : UniversallyClosed (projectiveSpaceMap k n) := projectiveClosed k n
  have hx' : UniversallyClosed x := by
    rw [← hix]
    infer_instance
  let f := H.projection
  have hf : LocallyOfFinitePresentation f := H.finitelyPresentedFamily
  have hflat : Flat f := H.flatFamily
  have hc : IsClosedImmersion H.embedding := H.closedEmbedding
  have hclosed : UniversallyClosed f := by
    change UniversallyClosed (H.embedding ≫ pullback.snd x H.base)
    infer_instance
  let Z : Set H.family := (f.smoothLocus : Set H.family)ᶜ
  refine ⟨⟨(f '' Z)ᶜ, (f.isClosedMap Z f.smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩, ?_⟩
  intro a ha
  change a (IsLocalRing.closedPoint k) ∉ f '' Z ↔ Smooth (pullback.snd f a)
  constructor
  · intro h
    apply smooth_of_range_in_locus
    rw [Scheme.Pullback.range_fst]
    rintro z ⟨p, hp⟩
    have e : p = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    subst p
    by_contra hz
    exact h ⟨z, hz, hp.symm⟩
  · intro h
    have hs := smooth_rational_to_fiber f a H.base ha
    rintro ⟨z, hz, he⟩
    have hs' : Smooth (f.fiberToSpecResidueField (f z)) := by rwa [he]
    exact hz (mem_locus_of_smooth_fiber f z hs')
