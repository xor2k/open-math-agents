import OMAStatements.S_mo_235484

open OMA.S_mo_235484
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open HomogeneousLocalization TopologicalSpace Topology

namespace OMA.Mo235484

universe u

variable (R : Type u) [CommRing R]

abbrev gr := MvPolynomial.homogeneousSubmodule (Fin 2) R

noncomputable instance : GradedAlgebra (gr R) := MvPolynomial.gradedAlgebra

noncomputable abbrev Line := Proj (gr R)

abbrev Chart (i : Fin 2) := Away (gr R) (MvPolynomial.X i)

lemma x_mem (i : Fin 2) : (MvPolynomial.X i : MvPolynomial (Fin 2) R) ∈ gr R 1 :=
  MvPolynomial.isHomogeneous_X R i

noncomputable def constants : R ≃+* gr R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
  invFun a := MvPolynomial.constantCoeff a.1
  left_inv r := MvPolynomial.constantCoeff_C _ r
  right_inv a := Subtype.ext
    ((MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := a.1)).mpr a.2)).symm)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)

lemma constants_eq :
    (constants R).toRingHom =
      (GradedRing.projZeroRingHom' (gr R)).comp MvPolynomial.C := by
  ext r : 1
  exact (GradedRing.projZeroRingHom'_apply_coe (gr R) (constants R r)).symm

set_option maxHeartbeats 1500000 in
lemma adjoin_X : Algebra.adjoin (gr R 0)
    (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R)) = ⊤ := by
  let B := Algebra.adjoin (gr R 0) (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R))
  let C : Subalgebra R (MvPolynomial (Fin 2) R) :=
    { B.toSubsemiring with
      algebraMap_mem' := fun r => B.algebraMap_mem (constants R r) }
  have h : Algebra.adjoin R (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R)) ≤ C :=
    Algebra.adjoin_le fun _ hz => show _ ∈ B from Algebra.subset_adjoin hz
  rw [MvPolynomial.adjoin_range_X] at h
  exact top_unique (fun x _ => h (show x ∈ (⊤ : Subalgebra R (MvPolynomial (Fin 2) R)) from trivial))

instance : Algebra.FiniteType (gr R 0) (MvPolynomial (Fin 2) R) :=
  ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, adjoin_X R⟩⟩

noncomputable def ratio (i j : Fin 2) : Chart R i :=
  Away.mk (gr R) (x_mem R i) 1 (MvPolynomial.X j) (x_mem R j)

lemma ratio_self (i : Fin 2) : ratio R i i = 1 := by
  apply val_injective
  simp [ratio, val_one]

noncomputable def chartHom (i : Fin 2) : Polynomial (gr R 0) →ₐ[gr R 0] Chart R i :=
  Polynomial.aeval (ratio R i (1 - i))

noncomputable def dehom (i : Fin 2) : MvPolynomial (Fin 2) R →+* Polynomial (gr R 0) :=
  MvPolynomial.eval₂Hom (R := R) (S₁ := Polynomial (gr R 0)) (σ := Fin 2)
    (Polynomial.C.comp (constants R).toRingHom)
    (fun j => if j = i then 1 else Polynomial.X)

lemma dehom_x (i : Fin 2) : dehom R i (MvPolynomial.X i) = 1 := by
  simp [dehom, MvPolynomial.eval₂Hom_X']

noncomputable def chartInv (i : Fin 2) : Chart R i →+* Polynomial (gr R 0) :=
  (Localization.awayLift (R := MvPolynomial (Fin 2) R) (P := Polynomial (gr R 0))
    (dehom R i) (MvPolynomial.X i) (dehom_x R i ▸ isUnit_one)).comp (algebraMap (Chart R i) _)

lemma chartInv_ratio (i j : Fin 2) :
    chartInv R i (ratio R i j) = if j = i then 1 else Polynomial.X := by
  change (Localization.awayLift (R := MvPolynomial (Fin 2) R) (P := Polynomial (gr R 0))
    (dehom R i) (MvPolynomial.X i) (dehom_x R i ▸ isUnit_one))
    (ratio R i j).val = _
  rw [ratio, Away.val_mk, Localization.awayLift_mk (R := MvPolynomial (Fin 2) R)
    (A := Polynomial (gr R 0)) (dehom R i) (MvPolynomial.X i) _ 1
    (by rw [mul_one, dehom_x])]
  simp [dehom, MvPolynomial.eval₂Hom_X']

lemma chartInv_C (i : Fin 2) (c : gr R 0) :
    chartInv R i (algebraMap (gr R 0) (Chart R i) c) = Polynomial.C c := by
  obtain ⟨a, rfl⟩ := (constants R).surjective c
  change (Localization.awayLift (R := MvPolynomial (Fin 2) R) (P := Polynomial (gr R 0))
    (dehom R i) (MvPolynomial.X i) (dehom_x R i ▸ isUnit_one))
    (Localization.mk (MvPolynomial.C a) ⟨(MvPolynomial.X i) ^ 0, ⟨0, rfl⟩⟩) = _
  rw [Localization.awayLift_mk (R := MvPolynomial (Fin 2) R)
    (A := Polynomial (gr R 0)) (dehom R i) (MvPolynomial.X i) _ 1
    (by rw [mul_one, dehom_x])]
  simp [dehom]

lemma chart_leftInv (i : Fin 2) : Function.LeftInverse (chartInv R i) (chartHom R i) := by
  have hne : 1 - i ≠ i := by fin_cases i <;> decide
  have h : (chartInv R i).comp (chartHom R i).toRingHom = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [chartHom, chartInv_C]
    · simp [chartHom, chartInv_ratio, hne]
  intro x
  exact DFunLike.congr_fun h x

lemma ratio_prod (i : Fin 2) (a : ℕ) (e : Fin 2 → ℕ) (h : ∑ j, e j • (1 : ℕ) = a • 1) :
    Away.mk (gr R) (x_mem R i) a (∏ j, MvPolynomial.X j ^ e j)
      (h ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ => x_mem R j) =
      ∏ j, ratio R i j ^ e j := by
  have ha : a = e 0 + e 1 := by simpa [Fin.sum_univ_two] using h.symm
  apply val_injective
  simp only [Fin.prod_univ_two, val_mul, val_pow, Away.val_mk, ratio,
    Localization.mk_pow, Localization.mk_mul]
  congr 1
  apply Subtype.ext
  simp [ha, pow_add]

lemma chart_surj (i : Fin 2) : Function.Surjective (chartHom R i) := by
  rw [← AlgHom.range_eq_top, ← top_le_iff]
  change ⊤ ≤ (chartHom R i).range.toSubmodule
  rw [← Away.span_mk_prod_pow_eq_top (x_mem R i) MvPolynomial.X
    (adjoin_X R) (fun _ => 1) (x_mem R), Submodule.span_le]
  rintro _ ⟨a, e, h, rfl⟩
  rw [ratio_prod R i a e h]
  change (∏ j, ratio R i j ^ e j) ∈ (chartHom R i).range
  apply prod_mem
  intro j _
  apply pow_mem
  by_cases hij : j = i
  · subst j
    rw [ratio_self]
    exact one_mem _
  · have hj : j = 1 - i := by fin_cases i <;> fin_cases j <;> simp_all
    rw [hj]
    exact ⟨Polynomial.X, Polynomial.aeval_X _⟩

noncomputable def chartEquiv (i : Fin 2) : Polynomial R ≃+* Chart R i :=
  (Polynomial.mapEquiv (constants R)).trans
    (AlgEquiv.ofBijective (chartHom R i)
      ⟨(chart_leftInv R i).injective, chart_surj R i⟩).toRingEquiv

noncomputable def π : Line R ⟶ Spec (.of R) :=
  Proj.toSpecZero (gr R) ≫ Spec.map (CommRingCat.ofHom (constants R).toRingHom)

instance : IsProper (π R) := by
  let e := Scheme.Spec.mapIso ((constants R).toCommRingCatIso.op)
  change IsProper (Proj.toSpecZero (gr R) ≫ e.hom)
  infer_instance

noncomputable def chartι (i : Fin 2) : Spec (.of (Polynomial R)) ⟶ Line R :=
  Spec.map (CommRingCat.ofHom (chartEquiv R i).symm.toRingHom) ≫
    Proj.awayι (gr R) (MvPolynomial.X i) (x_mem R i) Nat.zero_lt_one

instance (i : Fin 2) : IsOpenImmersion (chartι R i) := by
  let e := Scheme.Spec.mapIso ((chartEquiv R i).toCommRingCatIso.op)
  change IsOpenImmersion (e.inv ≫ Proj.awayι (gr R) (MvPolynomial.X i)
    (x_mem R i) Nat.zero_lt_one)
  infer_instance

lemma chart_comp (i : Fin 2) : chartι R i ≫ π R =
    Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) := by
  simp only [chartι, π, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply congrArg CommRingCat.ofHom
  apply RingHom.ext
  intro r
  apply (chartEquiv R i).injective
  change (chartEquiv R i) ((chartEquiv R i).symm
    (fromZeroRingHom (gr R) _ (constants R r))) = (chartEquiv R i) (Polynomial.C r)
  rw [RingEquiv.apply_symm_apply]
  symm
  change (chartHom R i) (Polynomial.map (constants R).toRingHom (Polynomial.C r)) = _
  rw [Polynomial.map_C]
  exact (chartHom R i).commutes (constants R r)

noncomputable def lineCover : (Line R).OpenCover where
  I₀ := Fin 2
  X _ := Spec (.of (Polynomial R))
  f := chartι R
  mem₀ := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => inferInstance⟩
    have hc := Proj.iSup_basicOpen_eq_top' (gr R) (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R)
      (fun i => ⟨1, x_mem R i⟩) (adjoin_X R)
    have hm : x ∈ ⨆ i : Fin 2, Proj.basicOpen (gr R) (MvPolynomial.X i) := by
      rw [hc]
      exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hm
    have hrange : (chartι R i).opensRange = Proj.basicOpen (gr R) (MvPolynomial.X i) := by
      let e := Scheme.Spec.mapIso ((chartEquiv R i).toCommRingCatIso.op)
      change (e.inv ≫ Proj.awayι _ _ (x_mem R i) Nat.zero_lt_one).opensRange = _
      rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
    rw [← hrange] at hi
    obtain ⟨z, rfl⟩ := hi
    exact ⟨i, z, rfl⟩

instance : Flat (π R) := by
  have (i : (lineCover R).I₀) : IsAffine ((lineCover R).X i) :=
    inferInstanceAs (IsAffine (Spec (.of (Polynomial R))))
  apply HasRingHomProperty.of_source_openCover (P := @AlgebraicGeometry.Flat) (lineCover R)
  intro i
  let j : Fin 2 := i
  change ((chartι R j ≫ π R).appTop).hom.Flat
  apply HasRingHomProperty.appTop @AlgebraicGeometry.Flat
  rw [chart_comp, Flat.SpecMap_iff]
  exact (RingHom.flat_algebraMap_iff (R := R) (S := Polynomial R)).2 inferInstance

noncomputable def origin [IsDomain R] : Line R where
  asHomogeneousIdeal := ⊥
  isPrime := by change (⊥ : Ideal (MvPolynomial (Fin 2) R)).IsPrime; infer_instance
  not_irrelevant_le := by
    intro h
    have hx : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ∈
        HomogeneousIdeal.irrelevant (gr R) := by
      change _ ∈ (HomogeneousIdeal.irrelevant (gr R)).toIdeal
      rw [HomogeneousIdeal.irrelevant_eq_span]
      exact Ideal.subset_span (Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨Nat.zero_lt_one, x_mem R 0⟩⟩)
    exact MvPolynomial.X_ne_zero (R := R) 0 (Ideal.mem_bot.mp
      (show _ ∈ (⊥ : Ideal (MvPolynomial (Fin 2) R)) from h hx))

instance [IsDomain R] : IrreducibleSpace (Line R) := by
  have h : IsGenericPoint (origin R) Set.univ := by
    apply isGenericPoint_iff_specializes.mpr
    intro y
    simp only [Set.mem_univ, iff_true, specializes_iff_mem_closure]
    exact (ProjectiveSpectrum.le_iff_mem_closure (gr R) (origin R) y).mp
      (show (⊥ : HomogeneousIdeal (gr R)) ≤ y.asHomogeneousIdeal from bot_le)
  exact { toNonempty := ⟨origin R⟩, isPreirreducible_univ := h.isIrreducible.isPreirreducible }

lemma cover_dim_le {W : Scheme.{u}} (C : W.OpenCover)
    (d : WithBot ℕ∞) (h : ∀ i, topologicalKrullDim (C.X i) ≤ d) :
    topologicalKrullDim W ≤ d := by
  classical
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le (fun Z => ?_)
  obtain ⟨i, w, hw⟩ := C.exists_eq (irreducibleSetEquivPoints Z)
  let V := irreducibleSetEquivPoints.symm w
  have he : IrreducibleCloseds.map (C.f i) (C.f i).continuous V = Z := by
    rw [← irreducibleSetEquivPoints.symm_apply_apply Z, ← hw]
    ext : 1
    simp [V, IrreducibleCloseds.map, closure_image_closure (C.f i).continuous]
  rw [← he, (C.f i).isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim V).trans (h i)

lemma line_dim (K : Type u) [Field K] : topologicalKrullDim (Line K) = 1 := by
  have h : topologicalKrullDim (Spec (.of (Polynomial K))) = 1 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
      (IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField _))
  refine le_antisymm (cover_dim_le (lineCover K) 1 (fun _ => h.le)) ?_
  rw [← h]
  exact (chartι K 0).isOpenEmbedding.isInducing.topologicalKrullDim_le

instance [IsDomain R] : IsIntegral (Line R) := by
  let (i : (lineCover R).I₀) : AlgebraicGeometry.IsReduced ((lineCover R).X i) :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Polynomial R))))
  let := AlgebraicGeometry.IsReduced.of_openCover (Line R) (lineCover R)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

lemma flat_at_open {A X Y : Scheme.{u}} (i : A ⟶ X) (f : X ⟶ Y)
    [IsOpenImmersion i] (h : Flat (i ≫ f)) (x : A) :
    (f.stalkMap (i x)).hom.Flat := by
  have hf := (Flat.iff_flat_stalkMap _).mp h x
  rw [Scheme.Hom.stalkMap_comp] at hf
  change ((f.stalkMap (i x) ≫ i.stalkMap x).hom).Flat at hf
  rw [CommRingCat.hom_comp] at hf
  have hi : (inv (i.stalkMap x)).hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (inv (i.stalkMap x)))
  have hh := hf.comp hi
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id] at hh
  exact hh

lemma flat_desc {U V Y : Scheme.{u}} (l : U ⟶ Y) (r : V ⟶ Y) [Flat l] [Flat r] :
    Flat (coprod.desc l r) := by
  apply Flat.of_stalkMap
  intro z
  obtain ⟨x, rfl⟩ := (coprodMk U V).surjective z
  cases x with
  | inl x =>
    rw [coprodMk_inl]
    exact flat_at_open coprod.inl _ (by simpa only [coprod.inl_desc]) x
  | inr x =>
    rw [coprodMk_inr]
    exact flat_at_open coprod.inr _ (by simpa only [coprod.inr_desc]) x

lemma reducible_sum (U V : Scheme.{u}) [Nonempty U] [Nonempty V] :
    ¬ PreirreducibleSpace ↥(U ⨿ V) := by
  intro hc
  obtain ⟨x⟩ := ‹Nonempty U›
  obtain ⟨y⟩ := ‹Nonempty V›
  let i : U ⟶ U ⨿ V := coprod.inl
  let j : V ⟶ U ⨿ V := coprod.inr
  have h := hc.isPreirreducible_univ (Set.range i) (Set.range j)
    (i.isOpenEmbedding.isOpen_range) (j.isOpenEmbedding.isOpen_range)
    ⟨i x, Set.mem_univ _, ⟨x, rfl⟩⟩ ⟨j y, Set.mem_univ _, ⟨y, rfl⟩⟩
  obtain ⟨z, _, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  exact inl_ne_inr U V a b (ha.trans hb.symm)

noncomputable def leftFiberMap {U V Y : Scheme.{u}} (l : U ⟶ Y) (r : V ⟶ Y) (y : Y) :
    l.fiber y ⟶ (coprod.desc l r).fiber y :=
  pullback.map l (Y.fromSpecResidueField y) (coprod.desc l r) (Y.fromSpecResidueField y)
    coprod.inl (𝟙 _) (𝟙 _) (by rw [Category.comp_id, coprod.inl_desc]) (by simp)

lemma leftFiberMap_ι {U V Y : Scheme.{u}} (l : U ⟶ Y) (r : V ⟶ Y) (y : Y) :
    leftFiberMap l r y ≫ (coprod.desc l r).fiberι y = l.fiberι y ≫ coprod.inl := by
  apply pullback.lift_fst

lemma leftFiberMap_iso {U V Y : Scheme.{u}} (l : U ⟶ Y) (r : V ⟶ Y) (y : Y)
    (hn : ∀ v : V, r v ≠ y) : IsIso (leftFiberMap l r y) := by
  let f := coprod.desc l r
  apply (isIso_iff_isOpenImmersion_and_surjective _).mpr
  refine ⟨?_, ⟨?_⟩⟩
  · unfold leftFiberMap
    apply Scheme.pullback_map_isOpenImmersion
  · intro z
    have hz : f (f.fiberι y z) = y := by
      have hh := (f.range_fiberι y).le ⟨z, rfl⟩
      exact hh
    obtain ⟨w, hw⟩ := (coprodMk U V).surjective (f.fiberι y z)
    cases w with
    | inr v =>
        have hw' : (coprod.inr : V ⟶ U ⨿ V) v = f.fiberι y z := by simpa using hw
        exfalso
        apply hn v
        calc
          r v = f ((coprod.inr : V ⟶ U ⨿ V) v) := by
            change r v = (coprod.inr ≫ coprod.desc l r) v
            rw [coprod.inr_desc]
          _ = y := by rw [hw', hz]
    | inl x =>
        have hw' : (coprod.inl : U ⟶ U ⨿ V) x = f.fiberι y z := by simpa using hw
        have hx : l x ∈ ({y} : Set Y) := by
          change l x = y
          calc
            l x = f ((coprod.inl : U ⟶ U ⨿ V) x) := by
              change l x = (coprod.inl ≫ coprod.desc l r) x
              rw [coprod.inl_desc]
            _ = y := by rw [hw', hz]
        obtain ⟨a, ha⟩ := (l.range_fiberι y).ge hx
        refine ⟨a, ?_⟩
        apply (f.fiberHomeo y).injective
        apply Subtype.ext
        change f.fiberι y (leftFiberMap l r y a) = f.fiberι y z
        rw [← Scheme.Hom.comp_apply, leftFiberMap_ι, Scheme.Hom.comp_apply, ha, hw']

variable (K : Type u) [Field K]

noncomputable abbrev Base := Spec (.of (Polynomial K))

noncomputable def p : Base K ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))

instance : LocallyOfFiniteType (p K) := by
  rw [p, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

lemma quasiProjective : IsQuasiProjectiveOverField (p K) := by
  refine ⟨1, chartι K 0, inferInstance, ?_⟩
  change chartι K 0 ≫ Proj.toSpecZero (gr K) ≫
    Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' (gr K)).comp MvPolynomial.C)) = p K
  rw [← constants_eq]
  exact chart_comp K 0

noncomputable abbrev Generic := Spec (.of (FractionRing (Polynomial K)))

noncomputable def genericMap : Generic K ⟶ Base K :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (FractionRing (Polynomial K))))

instance : Flat (genericMap K) := by
  rw [genericMap, Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  exact IsLocalization.flat (FractionRing (Polynomial K)) (nonZeroDivisors (Polynomial K))

lemma genericMap_apply (x : Generic K) : genericMap K x = (⊥ : PrimeSpectrum (Polynomial K)) := by
  have he : x = (⊥ : PrimeSpectrum (FractionRing (Polynomial K))) := Subsingleton.elim _ _
  subst x
  change PrimeSpectrum.comap (algebraMap (Polynomial K) (FractionRing (Polynomial K)))
    (⊥ : PrimeSpectrum (FractionRing (Polynomial K))) = ⊥
  apply PrimeSpectrum.ext
  ext a
  change algebraMap (Polynomial K) (FractionRing (Polynomial K)) a ∈
    (⊥ : Ideal (FractionRing (Polynomial K))) ↔ a ∈ (⊥ : Ideal (Polynomial K))
  simp only [Ideal.mem_bot]
  exact map_eq_zero_iff _ (IsFractionRing.injective _ _)

lemma genericMap_avoids (y : Base K) (hy : IsClosed ({y} : Set (Base K))) (x : Generic K) :
    genericMap K x ≠ y := by
  rw [genericMap_apply]
  intro h
  have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mp hy
  rw [← h] at hm
  let z : PrimeSpectrum (Polynomial K) :=
    PrimeSpectrum.comap (Polynomial.evalRingHom 0) (⊥ : PrimeSpectrum K)
  have he : (⊥ : Ideal (Polynomial K)) = z.asIdeal := hm.eq_of_le z.isPrime.ne_top bot_le
  have hx : (Polynomial.X : Polynomial K) ∈ z.asIdeal := by
    change (Polynomial.evalRingHom 0) Polynomial.X ∈ (⊥ : Ideal K)
    simp
  rw [← he, Ideal.mem_bot] at hx
  exact Polynomial.X_ne_zero hx

noncomputable abbrev Family := pullback (π K) (p K)

noncomputable abbrev projection : Family K ⟶ Base K := pullback.snd _ _

instance : Flat (projection K) := by
  unfold projection
  infer_instance

instance : Nonempty (Family K) := by
  let q : Spec (.of K) ⟶ Base K :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
  have hq : q ≫ p K = 𝟙 _ := by
    simp only [q, p, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
    congr 2
    ext a
    simp
  let lift : Line K ⟶ Family K := pullback.lift (𝟙 _) (π K ≫ q)
    (by rw [Category.id_comp, Category.assoc, hq, Category.comp_id])
  exact ⟨lift (origin K)⟩

noncomputable abbrev Total := Family K ⨿ Generic K

noncomputable abbrev morphism : Total K ⟶ Base K := coprod.desc (projection K) (genericMap K)

instance : Flat (morphism K) := flat_desc _ _

lemma closed_fiber [IsAlgClosed K] (y : Base K) (hy : IsClosed ({y} : Set (Base K))) :
    IsIntegral ((morphism K).fiber y) ∧ IsProper ((morphism K).fiberι y ≫ morphism K ≫ p K) ∧
      topologicalKrullDim ((morphism K).fiber y) = 1 := by
  let g := (Base K).fromSpecResidueField y
  let j := leftFiberMap (projection K) (genericMap K) y
  let : IsIso j := leftFiberMap_iso _ _ _ (genericMap_avoids K y hy)
  let a := pullbackLeftPullbackSndIso (π K) (p K) g
  let : IsIso (g ≫ p K) := by
    change IsIso ((Base K).fromSpecResidueField y ≫ p K)
    rw [← SpecMap_residueFieldIsoBase_inv (p K) y hy]
    infer_instance
  let t := pullback.fst (π K) (g ≫ p K)
  let : IsIso t := by dsimp [t]; infer_instance
  let e : (morphism K).fiber y ≅ Line K := (asIso j).symm ≪≫ a ≪≫ asIso t
  have he : e.hom ≫ π K = (morphism K).fiberι y ≫ morphism K ≫ p K := by
    apply (cancel_epi j).mp
    change j ≫ (inv j ≫ a.hom ≫ t) ≫ π K =
      j ≫ (morphism K).fiberι y ≫ morphism K ≫ p K
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    have hι : j ≫ (morphism K).fiberι y ≫ morphism K ≫ p K =
        (projection K).fiberι y ≫ projection K ≫ p K := by
      change leftFiberMap (projection K) (genericMap K) y ≫
          (coprod.desc (projection K) (genericMap K)).fiberι y ≫
            coprod.desc (projection K) (genericMap K) ≫ p K = _
      rw [← Category.assoc (leftFiberMap _ _ _), leftFiberMap_ι, Category.assoc,
        ← Category.assoc (coprod.inl : Family K ⟶ Total K), coprod.inl_desc]
    rw [hι]
    change a.hom ≫ pullback.fst (π K) (g ≫ p K) ≫ π K =
      pullback.fst (pullback.snd (π K) (p K)) g ≫ pullback.snd (π K) (p K) ≫ p K
    rw [← Category.assoc a.hom, pullbackLeftPullbackSndIso_hom_fst, Category.assoc,
      pullback.condition]
  refine ⟨IsIntegral.of_isIso e.inv, ?_, ?_⟩
  · rw [← he]
    infer_instance
  · exact (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans (line_dim K)

end OMA.Mo235484

open OMA.Mo235484

theorem OMA.solution : type_of% @OMA.S_mo_235484.main := by
  let k := AlgebraicClosure (ULift ℚ)
  refine ⟨k, inferInstance, inferInstance, 1, Total k, Base k, p k, morphism k,
    Nat.one_pos, inferInstance, quasiProjective k, inferInstance, ?_, ?_⟩
  · intro y hy
    simpa using closed_fiber k y hy
  · exact reducible_sum (Family k) (Generic k)
