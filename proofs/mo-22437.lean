import OMAStatements.S_mo_22437

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace OMA.Core

/-- finite products of proper schemes over a base -/
lemma exists_prod (S : Scheme.{0}) : ∀ (m : ℕ) (P : Fin m → Scheme.{0}) (s : ∀ i, P i ⟶ S),
    (∀ i, IsProper (s i)) →
    ∃ (Q : Scheme.{0}) (t : Q ⟶ S) (p : ∀ i, Q ⟶ P i), IsProper t ∧ (∀ i, p i ≫ s i = t) ∧
      ∀ (T : Scheme.{0}) (c : T ⟶ S) (f : ∀ i, T ⟶ P i), (∀ i, f i ≫ s i = c) →
        ∃ g : T ⟶ Q, g ≫ t = c ∧ ∀ i, g ≫ p i = f i := by
  intro m
  induction m with
  | zero =>
    intro P s _
    exact ⟨S, 𝟙 S, fun i => i.elim0, inferInstance, fun i => i.elim0,
      fun T c f _ => ⟨c, by simp, fun i => i.elim0⟩⟩
  | succ m ih =>
    intro P s hs
    obtain ⟨Q, t, p, ht, hp, hu⟩ := ih (fun i => P i.succ) (fun i => s i.succ) (fun i => hs i.succ)
    have h0 := hs 0
    refine ⟨pullback (s 0) t, pullback.snd (s 0) t ≫ t,
      Fin.cons (pullback.fst (s 0) t) (fun i => pullback.snd (s 0) t ≫ p i), inferInstance, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using pullback.condition
      · simp [hp]
    · intro T c f hf
      obtain ⟨g, hg1, hg2⟩ := hu T c (fun i => f i.succ) (fun i => hf i.succ)
      refine ⟨pullback.lift (f 0) g (by rw [hf, hg1]), by rw [← Category.assoc, pullback.lift_snd, hg1], fun i => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact pullback.lift_fst _ _ _
      · change pullback.lift (f 0) g _ ≫ pullback.snd (s 0) t ≫ p i = f i.succ
        rw [← Category.assoc, pullback.lift_snd, hg2]

lemma image_reduced {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] [IsReduced X] :
    IsReduced f.image := by
  have h : ∀ U : Y.affineOpens, IsReduced ((f.imageι ⁻¹ᵁ U.1 : f.image.Opens) : Scheme.{0}) := by
    intro U
    have hU : IsAffineOpen (f.imageι ⁻¹ᵁ U.1) := U.2.preimage f.imageι
    have : IsAffine ((f.imageι ⁻¹ᵁ U.1 : f.image.Opens) : Scheme.{0}) := hU
    have h1 : _root_.IsReduced Γ(f.image, f.imageι ⁻¹ᵁ U.1) :=
      isReduced_of_injective _ (f.toImage_app_injective U)
    have h2 : _root_.IsReduced Γ((f.imageι ⁻¹ᵁ U.1 : f.image.Opens), ⊤) :=
      isReduced_of_injective (f.imageι ⁻¹ᵁ U.1).topIso.hom.hom
        (f.imageι ⁻¹ᵁ U.1).topIso.commRingCatIsoToRingEquiv.injective
    exact isReduced_of_isAffine_isReduced _
  have hc : ⨆ U : Y.affineOpens, (f.imageι ⁻¹ᵁ U.1) = ⊤ := by
    have := iSup_affineOpens_eq_top Y
    rw [← Scheme.Hom.preimage_iSup, this]
    rfl
  have : ∀ i, IsReduced ((f.image.openCoverOfIsOpenCover _ hc).X i) := fun i => h i
  exact IsReduced.of_openCover _ (f.image.openCoverOfIsOpenCover _ hc)

lemma image_integral {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] [IsIntegral X] :
    IsIntegral f.image := by
  have := image_reduced f
  have : Nonempty f.image := ⟨f.toImage (Classical.arbitrary X)⟩
  have : IrreducibleSpace f.image := by
    have h : IsIrreducible (closure (Set.range f.toImage)) := by
      rw [← Set.image_univ]
      exact ((IrreducibleSpace.isIrreducible_univ X).image _ f.toImage.continuous.continuousOn).closure
    rw [f.toImage.denseRange.closure_range] at h
    exact (irreducibleSpace_def _).mpr h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- Closure of the graph of a morphism defined on a nonempty open subscheme. -/
lemma graph {S X P U : Scheme.{0}} (sX : X ⟶ S) (sP : P ⟶ S) [IsProper sP] [IsIntegral X]
    [IsNoetherian X] (u : U ⟶ X) [IsOpenImmersion u] [Nonempty U] (φ : U ⟶ P)
    (h : u ≫ sX = φ ≫ sP) :
    ∃ (X' : Scheme.{0}) (π : X' ⟶ X) (q : X' ⟶ P) (σ : U ⟶ X'), IsIntegral X' ∧ IsProper π ∧
      IsDominant σ ∧ σ ≫ π = u ∧ σ ≫ q = φ ∧ ∃ w : π ≫ sX = q ≫ sP,
        IsClosedImmersion (pullback.lift π q w) ∧ IsPullback σ (𝟙 U) π u := by
  have hUi : IsIntegral U := isIntegral_of_isOpenImmersion u
  have hUn : NoetherianSpace U := u.isOpenEmbedding.isInducing.noetherianSpace
  let g : U ⟶ pullback sX sP := pullback.lift u φ h
  have hg : QuasiCompact g := inferInstance
  have h1 : IsIntegral g.image := image_integral g
  let π : g.image ⟶ X := g.imageι ≫ pullback.fst sX sP
  let q : g.image ⟶ P := g.imageι ≫ pullback.snd sX sP
  have hπ : IsProper π := inferInstance
  have e1 : g.toImage ≫ π = u := by
    simp only [π, ← Category.assoc, Scheme.Hom.toImage_imageι]
    exact pullback.lift_fst _ _ _
  have e2 : g.toImage ≫ q = φ := by
    simp only [q, ← Category.assoc, Scheme.Hom.toImage_imageι]
    exact pullback.lift_snd _ _ _
  have w : π ≫ sX = q ≫ sP := by simp [π, q, pullback.condition]
  have hl : pullback.lift π q w = g.imageι := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  refine ⟨g.image, π, q, g.toImage, h1, hπ, inferInstance, e1, e2, w, ?_, ?_⟩
  · rw [hl]; infer_instance
  · -- the preimage of `U` is `U`
    let a : pullback π u ⟶ g.image := pullback.fst π u
    let b : pullback π u ⟶ U := pullback.snd π u
    have hab : a ≫ π = b ≫ u := pullback.condition
    let s : U ⟶ pullback π u := pullback.lift g.toImage (𝟙 U) (by simp [e1])
    have s1 : s ≫ a = g.toImage := pullback.lift_fst _ _ _
    have s2 : s ≫ b = 𝟙 U := pullback.lift_snd _ _ _
    have hd : IsDominant (s ≫ a) := by rw [s1]; infer_instance
    have hs : IsDominant s := IsDominant.of_comp_of_isOpenImmersion s a
    have hr : IsReduced (pullback π u) := isReduced_of_isOpenImmersion a
    have hbs : b ≫ s = 𝟙 _ := by
      rw [← cancel_mono a, Category.assoc, s1, Category.id_comp]
      refine ext_of_isDominant_of_isSeparated π (by rw [Category.assoc, e1, hab]) s ?_
      rw [← Category.assoc, s2, Category.id_comp, s1]
    have hi : IsIso s := ⟨b, s2, hbs⟩
    exact IsPullback.of_iso_pullback ⟨by simp [e1]⟩ (asIso s) s1 s2

/-- An immersion of a noetherian integral scheme into a proper scheme gives a compactification. -/
lemma compactify {S X P : Scheme.{0}} (sP : P ⟶ S) [IsProper sP] [IsIntegral X] [NoetherianSpace X]
    (i : X ⟶ P) [IsImmersion i] :
    ∃ (Y : Scheme.{0}) (j : X ⟶ Y) (t : Y ⟶ S), IsIntegral Y ∧ IsProper t ∧ IsOpenImmersion j ∧
      IsDominant j ∧ j ≫ t = i ≫ sP := by
  have : QuasiCompact i := inferInstance
  exact ⟨i.image, i.toImage, i.imageι ≫ sP, image_integral i, inferInstance, inferInstance,
    inferInstance, by simp⟩

end OMA.Core

namespace OMA.P22437

open OMA.S_mo_22437

section Projective

variable (K : Type) [CommRing K] (n : ℕ)

abbrev Gr := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

lemma algebraMap_zero_surj : Function.Surjective (algebraMap K (Gr K n 0)) := by
  intro x
  have hx : (x : MvPolynomial (Fin (n + 1)) K).totalDegree = 0 :=
    Nat.le_zero.mp (MvPolynomial.IsHomogeneous.totalDegree_le x.2)
  refine ⟨MvPolynomial.coeff 0 (x : MvPolynomial (Fin (n + 1)) K), Subtype.ext ?_⟩
  exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hx).symm

instance projSpace_proper : IsProper (projSpaceStr K n) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap K (Gr K n 0)))) :=
    IsClosedImmersion.spec_of_surjective _ (algebraMap_zero_surj K n)
  have : IsScalarTower K (Gr K n 0) (MvPolynomial (Fin (n + 1)) K) :=
    ⟨fun a b c => smul_mul_assoc a (b : MvPolynomial (Fin (n + 1)) K) c⟩
  have : Algebra.FiniteType (Gr K n 0) (MvPolynomial (Fin (n + 1)) K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  unfold projSpaceStr
  infer_instance

variable {K n}

lemma X_deg (i : Fin (n + 1)) : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) ∈ Gr K n 1 :=
  MvPolynomial.isHomogeneous_X K i

/-- the coordinate `X j / X i` on the chart `i` -/
noncomputable def ratio (i j : Fin (n + 1)) :
    HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i) :=
  HomogeneousLocalization.Away.mk (Gr K n) (X_deg i) 1 (MvPolynomial.X j)
    (by simpa using X_deg j)

/-- the inclusion of the chart `i` -/
noncomputable abbrev chart (i : Fin (n + 1)) :
    Spec (CommRingCat.of (HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i))) ⟶ projSpace K n :=
  Proj.awayι (Gr K n) (MvPolynomial.X i) (X_deg i) one_pos

/-- the ring map from the chart ring given by the values of the coordinates -/
noncomputable def chartHom {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) :
    HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i) →+* B :=
  (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K))
    (MvPolynomial.X i) (g := (MvPolynomial.aeval b : MvPolynomial (Fin (n + 1)) K →ₐ[K] B).toRingHom)
    (by simp [hb])).comp (algebraMap _ _)

lemma chartHom_apply {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1)
    (z : HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i)) :
    chartHom (K := K) i b hb z = IsLocalization.Away.lift
      (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K))
      (MvPolynomial.X i) (g := (MvPolynomial.aeval b : MvPolynomial (Fin (n + 1)) K →ₐ[K] B).toRingHom)
      (by simp [hb]) z.val := rfl

lemma chartHom_ratio {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) (j : Fin (n + 1)) :
    chartHom (K := K) i b hb (ratio i j) = b j := by
  have h1 : (ratio i j).val * algebraMap (MvPolynomial (Fin (n + 1)) K)
      (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) (MvPolynomial.X i) =
      algebraMap (MvPolynomial (Fin (n + 1)) K) _ (MvPolynomial.X j) := by
    simp only [ratio, HomogeneousLocalization.Away.val_mk, pow_one]
    rw [Localization.mk_eq_mk'_apply]
    exact IsLocalization.mk'_spec _ _ ⟨MvPolynomial.X i, _⟩
  have h2 := congrArg (IsLocalization.Away.lift
    (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K))
    (MvPolynomial.X i) (g := (MvPolynomial.aeval b : MvPolynomial (Fin (n + 1)) K →ₐ[K] B).toRingHom)
    (by simp [hb])) h1
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h2
  simpa [chartHom_apply, hb] using h2

lemma chartHom_const {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) (c : K) :
    chartHom (K := K) i b hb (HomogeneousLocalization.fromZeroRingHom (Gr K n) _
      (algebraMap K (Gr K n 0) c)) = algebraMap K B c := by
  have h1 : (HomogeneousLocalization.fromZeroRingHom (Gr K n)
      (Submonoid.powers (MvPolynomial.X i)) (algebraMap K (Gr K n 0) c)).val =
      algebraMap (MvPolynomial (Fin (n + 1)) K)
        (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) (MvPolynomial.C c) := by
    exact Localization.mk_one_eq_algebraMap
      (M := Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) _
  rw [chartHom_apply, h1, IsLocalization.Away.lift_eq]
  simp

/-- the morphism to projective space with homogeneous coordinates `b`, where `b i = 1` -/
noncomputable def toProj {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) : Spec (CommRingCat.of B) ⟶ projSpace K n :=
  Spec.map (CommRingCat.ofHom (chartHom (K := K) i b hb)) ≫ chart i

lemma toProj_str {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) :
    toProj (K := K) i b hb ≫ projSpaceStr K n = Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
  simp only [toProj, chart, projSpaceStr, Category.assoc]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext c
  exact chartHom_const i b hb c

lemma chartHom_surj {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) (h : Algebra.adjoin K (Set.range b) = ⊤) :
    Function.Surjective (chartHom (K := K) i b hb) := by
  intro y
  have hy : y ∈ Algebra.adjoin K (Set.range b) := by rw [h]; trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ⟨_, chartHom_ratio i b hb j⟩
  | algebraMap c => exact ⟨_, chartHom_const i b hb c⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u + v, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u * v, map_mul _ _ _⟩

lemma toProj_immersion {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) (h : Algebra.adjoin K (Set.range b) = ⊤) :
    IsImmersion (toProj (K := K) i b hb) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (chartHom (K := K) i b hb))) :=
    IsClosedImmersion.spec_of_surjective _ (chartHom_surj i b hb h)
  unfold toProj
  infer_instance

/-- An algebra with `n` generators embeds in projective space of dimension `n`. -/
lemma embed {B : Type} [CommRing B] [Algebra K B] (a : Fin n → B)
    (h : Algebra.adjoin K (Set.range a) = ⊤) :
    ∃ f : Spec (CommRingCat.of B) ⟶ projSpace K n, IsImmersion f ∧
      f ≫ projSpaceStr K n = Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
  refine ⟨toProj (K := K) 0 (Fin.cons 1 a) rfl, toProj_immersion _ _ _ ?_, toProj_str _ _ _⟩
  rw [← top_le_iff, ← h]
  apply Algebra.adjoin_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.succ, by simp⟩

lemma iSup_chart : ⨆ i : Fin (n + 1), (chart (K := K) i).opensRange = ⊤ := by
  have h := Proj.iSup_basicOpen_eq_top' (Gr K n) (fun i : Fin (n + 1) => MvPolynomial.X i)
    (fun i => ⟨1, X_deg i⟩) (by
      rw [← top_le_iff]
      intro p _
      have hp : p ∈ Algebra.adjoin K (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)) := by
        rw [MvPolynomial.adjoin_range_X]; trivial
      induction hp using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin hx
      | algebraMap c =>
        exact (Algebra.adjoin (Gr K n 0) _).algebraMap_mem (algebraMap K (Gr K n 0) c)
      | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
      | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial))
  rw [← h]
  congr 1
  funext i
  exact Proj.opensRange_awayι (Gr K n) _ (X_deg i) one_pos

lemma exists_chart (x : projSpace K n) : ∃ i : Fin (n + 1), x ∈ (chart (K := K) i).opensRange := by
  have h : x ∈ (⨆ i : Fin (n + 1), (chart (K := K) i).opensRange) := by rw [iSup_chart]; trivial
  exact Opens.mem_iSup.mp h

/-- Coordinates of one point in two charts. -/
lemma ratio_rel {T : Type} [CommRing T] (i j l : Fin (n + 1))
    (f : HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i) →+* T)
    (g : HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X j) →+* T)
    (h : Spec.map (CommRingCat.ofHom f) ≫ chart i = Spec.map (CommRingCat.ofHom g) ≫ chart j) :
    g (ratio j l) * f (ratio i j) = f (ratio i l) := by
  let e := Proj.pullbackAwayιIso (Gr K n) (X_deg i) one_pos (X_deg j) one_pos
    (x := MvPolynomial.X i * MvPolynomial.X j) rfl
  let t := pullback.lift _ _ h ≫ e.hom
  let r := (Spec.preimage t).hom
  have ht : Spec.map (CommRingCat.ofHom r) = t := by simp [r]
  have h1 : f = r.comp (HomogeneousLocalization.awayMap (Gr K n) (X_deg j) rfl) := by
    have : CommRingCat.ofHom f = CommRingCat.ofHom
        (HomogeneousLocalization.awayMap (Gr K n) (X_deg j) rfl) ≫ CommRingCat.ofHom r := by
      apply Spec.map_injective
      rw [Spec.map_comp, ht]
      have q := Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left (Gr K n) (X_deg i) one_pos (X_deg j) one_pos
        (x := MvPolynomial.X i * MvPolynomial.X j) rfl
      change _ = (pullback.lift _ _ h ≫ e.hom) ≫ _
      rw [Category.assoc, q]
      exact (pullback.lift_fst _ _ _).symm
    exact congrArg CommRingCat.Hom.hom this
  have h2 : g = r.comp (HomogeneousLocalization.awayMap (Gr K n) (X_deg i) (mul_comm _ _)) := by
    have : CommRingCat.ofHom g = CommRingCat.ofHom
        (HomogeneousLocalization.awayMap (Gr K n) (X_deg i) (mul_comm _ _)) ≫ CommRingCat.ofHom r := by
      apply Spec.map_injective
      rw [Spec.map_comp, ht]
      have q := Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right (Gr K n) (X_deg i) one_pos (X_deg j) one_pos
        (x := MvPolynomial.X i * MvPolynomial.X j) rfl
      change _ = (pullback.lift _ _ h ≫ e.hom) ≫ _
      rw [Category.assoc, q]
      exact (pullback.lift_snd _ _ _).symm
    exact congrArg CommRingCat.Hom.hom this
  rw [h1, h2]
  simp only [RingHom.comp_apply, ← map_mul]
  congr 1
  apply HomogeneousLocalization.val_injective
  simp only [ratio, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one]
  ring

end Projective

lemma variety_noeth {k : Type} [Field k] {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of k)}
    (h : IsVariety s) : IsNoetherian X := by
  obtain ⟨_, _, _, _⟩ := h
  have : IsNoetherianRing (CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace X := by
    have := s.isCompact_preimage (U := ⊤) isCompact_univ
    exact ⟨this⟩
  exact {}

lemma compact_of_immersion {k : Type} [Field k] {X P : Scheme.{0}}
    {s : X ⟶ Spec (CommRingCat.of k)} (h : IsVariety s) (sP : P ⟶ Spec (CommRingCat.of k))
    [IsProper sP] (i : X ⟶ P) [IsImmersion i] (hi : i ≫ sP = s) : HasCompactification s := by
  have := variety_noeth h
  have := h.1
  obtain ⟨Y, j, t, h1, h2, h3, h4, h5⟩ := Core.compactify sP i
  exact ⟨Y, j, t, ⟨h1, inferInstance, inferInstance, inferInstance⟩, h2, h3, h4, h5.trans hi⟩

lemma affine_embeds {k : Type} [Field k] {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of k)}
    (h : IsVariety s) [IsAffine X] : IsQuasiProjective s := by
  obtain ⟨_, _, h3, _⟩ := h
  let φ : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appTop).hom
  letI : Algebra k Γ(X, ⊤) := φ.toAlgebra
  have hs : s = X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) := by
    change s = X.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appTop)
    simp only [Scheme.isoSpec, asIso_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      ← SpecMap_ΓSpecIso_hom]
    rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  have hft : RingHom.FiniteType φ := by
    have h4 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φ)) := by
      have : Spec.map (CommRingCat.ofHom φ) = X.isoSpec.inv ≫ s := by rw [hs, Iso.inv_hom_id_assoc]
      rw [this]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h4
  have hft' : Algebra.FiniteType k Γ(X, ⊤) := hft
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft'
  obtain ⟨g, hg, hg2⟩ := embed (K := k) (n := n) (B := Γ(X, ⊤)) (fun i => f (MvPolynomial.X i)) (by
    rw [Algebra.adjoin_range_eq_range_aeval, ← top_le_iff]
    intro y _
    obtain ⟨p, rfl⟩ := hf y
    refine ⟨p, ?_⟩
    exact congrArg (fun F : _ →ₐ[k] _ => F p) (MvPolynomial.aeval_unique f).symm)
  refine ⟨n, X.isoSpec.hom ≫ g, inferInstance, ?_⟩
  rw [Category.assoc, hg2, hs]

lemma part_one {k : Type} [Field k] {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of k)}
    (h : IsVariety s) (hX : IsAffine X ∨ IsQuasiProjective s) : HasCompactification s := by
  have hq : IsQuasiProjective s := by
    rcases hX with hX | hX
    · exact affine_embeds h
    · exact hX
  obtain ⟨n, i, hi, e⟩ := hq
  exact compact_of_immersion h (projSpaceStr k n) i e

lemma dominant_of_open {X U : Scheme.{0}} [IsIntegral X] [Nonempty U] (u : U ⟶ X)
    [IsOpenImmersion u] : IsDominant u :=
  ⟨u.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩

lemma chow {k : Type} [Field k] {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of k)}
    (h : IsVariety s) : ∃ (X' : Scheme.{0}) (π : X' ⟶ X), IsVariety (π ≫ s) ∧ IsProper π ∧
      Surjective π ∧ (∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (π ∣_ U)) ∧
      HasCompactification (π ≫ s) := by
  have hN := variety_noeth h
  have hv := h
  obtain ⟨hint, hsep, hlft, hqc⟩ := h
  -- a finite cover by nonempty affine opens
  obtain ⟨m, V, hVa, hVne, hVc⟩ : ∃ (m : ℕ) (V : Fin m → X.Opens), (∀ i, IsAffineOpen (V i)) ∧
      (∀ i, (V i : Set X).Nonempty) ∧ ∀ x : X, ∃ i, x ∈ V i := by
    have hx : ∀ x : X, ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W := by
      intro x
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact ⟨W, hW, hxW⟩
    choose W hW hxW using hx
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X))
      (fun x => (W x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxW x⟩)
    let e := T.equivFin
    refine ⟨T.card, fun i => W (e.symm i), fun i => hW _, fun i => ⟨_, hxW _⟩, fun x => ?_⟩
    have := hT (Set.mem_univ x)
    simp only [Set.mem_iUnion] at this
    obtain ⟨y, hy, hxy⟩ := this
    exact ⟨e ⟨y, hy⟩, by simpa using hxy⟩
  -- compactify every member of the cover
  have hc : ∀ i, HasCompactification ((V i).ι ≫ s) := by
    intro i
    have : Nonempty (V i) := (hVne i).to_subtype
    have : IsAffine (V i) := hVa i
    have : NoetherianSpace (V i) := (V i).ι.isOpenEmbedding.isInducing.noetherianSpace
    exact part_one ⟨isIntegral_of_isOpenImmersion (V i).ι, inferInstance, inferInstance,
      inferInstance⟩ (Or.inl inferInstance)
  choose P j t hPv hPp hjo hjd hjt using hc
  obtain ⟨Q, tQ, p, hQ, hp, hu⟩ := Core.exists_prod _ m P t hPp
  -- the common open subset
  let U : X.Opens := ⟨⋂ i, (V i : Set X), isOpen_iInter_of_finite fun i => (V i).isOpen⟩
  have hUV : ∀ i, U ≤ V i := fun i x hx => Set.mem_iInter.mp hx i
  have hUne : (U : Set X).Nonempty := by
    refine ⟨genericPoint X, Set.mem_iInter.mpr fun i => ?_⟩
    exact ((genericPoint_spec X).mem_open_set_iff (V i).isOpen).mpr (by simpa using hVne i)
  have hUne' : Nonempty (U : Scheme.{0}) := hUne.to_subtype
  obtain ⟨φ, hφ1, hφ2⟩ := hu U (U.ι ≫ s) (fun i => X.homOfLE (hUV i) ≫ j i) (fun i => by
    rw [Category.assoc, hjt, ← Category.assoc, Scheme.homOfLE_ι])
  obtain ⟨X', π, q, σ, hX', hπ, hσ, e1, e2, w, hcl, hpb⟩ := Core.graph s tQ U.ι φ hφ1.symm
  have hv' : IsVariety (π ≫ s) := ⟨hX', inferInstance, inferInstance, inferInstance⟩
  have hdom : IsDominant U.ι := dominant_of_open U.ι
  -- the open pieces
  let W : Fin m → Q.Opens := fun i => p i ⁻¹ᵁ (j i).opensRange
  have hA : ∀ i, ∀ x : X', π x ∈ V i → q x ∈ W i := by
    intro i x hx
    let T : X'.Opens := π ⁻¹ᵁ V i
    have hr : Set.range σ ⊆ Set.range T.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      change π (σ y) ∈ V i
      rw [← Scheme.Hom.comp_apply, e1]
      exact hUV i y.2
    let σ' : (U : Scheme.{0}) ⟶ T := IsOpenImmersion.lift T.ι σ hr
    have hσ' : σ' ≫ T.ι = σ := IsOpenImmersion.lift_fac _ _ _
    have : IsDominant (σ' ≫ T.ι) := by rw [hσ']; exact hσ
    have : IsDominant σ' := IsDominant.of_comp_of_isOpenImmersion σ' T.ι
    have key : (π ∣_ V i) ≫ j i = T.ι ≫ q ≫ p i := by
      have := hPp i
      refine ext_of_isDominant_of_isSeparated (t i) ?_ σ' ?_
      · simp only [Category.assoc, hjt, hp]
        rw [← w, ← Category.assoc, morphismRestrict_ι, Category.assoc]
      · have a1 : σ' ≫ (π ∣_ V i) = X.homOfLE (hUV i) := by
          rw [← cancel_mono (V i).ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hσ', e1,
            Scheme.homOfLE_ι]
        rw [← Category.assoc, a1, ← Category.assoc, hσ', ← Category.assoc, e2, hφ2]
    have h3 := congrArg (fun f => f ⟨x, hx⟩) key
    simp only [Scheme.Hom.comp_apply] at h3
    change p i (q x) ∈ (j i).opensRange
    exact ⟨_, h3⟩
  have hI : ∀ i, IsImmersion (q ∣_ W i) := by
    intro i
    let T : X'.Opens := q ⁻¹ᵁ W i
    have hr : Set.range σ ⊆ Set.range T.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      refine hA i _ ?_
      rw [← Scheme.Hom.comp_apply, e1]
      exact hUV i y.2
    let σ' : (U : Scheme.{0}) ⟶ T := IsOpenImmersion.lift T.ι σ hr
    have hσ' : σ' ≫ T.ι = σ := IsOpenImmersion.lift_fac _ _ _
    have : IsDominant (σ' ≫ T.ι) := by rw [hσ']; exact hσ
    have : IsDominant σ' := IsDominant.of_comp_of_isOpenImmersion σ' T.ι
    have hrW : Set.range ((W i).ι ≫ p i) ⊆ Set.range (j i) := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact y.2
    let d : (W i : Scheme.{0}) ⟶ V i := IsOpenImmersion.lift (j i) ((W i).ι ≫ p i) hrW
    have hd : d ≫ j i = (W i).ι ≫ p i := IsOpenImmersion.lift_fac _ _ _
    have key : (q ∣_ W i) ≫ d ≫ (V i).ι = T.ι ≫ π := by
      refine ext_of_isDominant_of_isSeparated s ?_ σ' ?_
      · have a1 : (d ≫ (V i).ι) ≫ s = (W i).ι ≫ tQ := by
          rw [Category.assoc, ← hjt, ← Category.assoc, hd, Category.assoc, hp]
        rw [Category.assoc, a1, ← Category.assoc, morphismRestrict_ι, Category.assoc, Category.assoc, w]
      · have a2 : σ' ≫ (q ∣_ W i) ≫ d = X.homOfLE (hUV i) := by
          rw [← cancel_mono (j i), Category.assoc, Category.assoc, hd, ← Category.assoc (q ∣_ W i),
            morphismRestrict_ι, ← Category.assoc, ← Category.assoc, hσ', e2, hφ2]
        have a3 : σ' ≫ (q ∣_ W i) ≫ d ≫ (V i).ι = (σ' ≫ (q ∣_ W i) ≫ d) ≫ (V i).ι := by
          simp only [Category.assoc]
        rw [a3, a2, Scheme.homOfLE_ι, ← Category.assoc, hσ', e1]
    have wg : (d ≫ (V i).ι) ≫ s = (W i).ι ≫ tQ := by
      rw [Category.assoc, ← hjt, ← Category.assoc, hd, Category.assoc, hp]
    have hg : (q ∣_ W i) ≫ pullback.lift (d ≫ (V i).ι) (W i).ι wg = T.ι ≫ pullback.lift π q w := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, key]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, morphismRestrict_ι]
    have : IsImmersion ((q ∣_ W i) ≫ pullback.lift (d ≫ (V i).ι) (W i).ι wg) := by
      rw [hg]; infer_instance
    exact IsImmersion.of_comp _ (pullback.lift (d ≫ (V i).ι) (W i).ι wg)
  have hq : IsImmersion q := by
    have : MorphismProperty.RespectsRight @IsImmersion @IsOpenImmersion :=
      ⟨fun i (_ : IsOpenImmersion i) f (_ : IsImmersion f) => (inferInstance : IsImmersion (f ≫ i))⟩
    refine IsZariskiLocalAtTarget.of_range_subset_iSup W ?_ hI
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := hVc (π x)
    exact Opens.mem_iSup.mpr ⟨i, hA i x hi⟩
  refine ⟨X', π, hv', hπ, ?_, ⟨U, hUne, ?_⟩, compact_of_immersion hv' tQ q w.symm⟩
  · have : IsDominant (σ ≫ π) := by rw [e1]; exact hdom
    have : IsDominant π := IsDominant.of_comp σ π
    exact surjective_of_isDominant_of_isClosed_range π π.isClosedMap.isClosed_range
  · have h2 := (isPullback_morphismRestrict π U).flip
    let e := hpb.isoIsPullback _ _ h2
    have he : e.hom ≫ (π ∣_ U) = 𝟙 _ := IsPullback.isoIsPullback_hom_snd _ _ hpb h2
    have : IsIso (e.hom ≫ (π ∣_ U)) := by rw [he]; infer_instance
    exact IsIso.of_isIso_comp_left e.hom _

end OMA.P22437

theorem OMA.solution : type_of% @OMA.S_mo_22437.main := by
  intro k _ X s h
  exact ⟨OMA.P22437.part_one h, OMA.P22437.chow h⟩
