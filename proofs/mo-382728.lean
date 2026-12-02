import OMAStatements.S_mo_382728

open CategoryTheory Category Limits Preadditive HomologicalComplex ZeroObject
open CochainComplex.HomComplex
open OMA.S_mo_382728

namespace OMA.S_mo_382728

variable {A : Type} [Ring A]

private abbrev ModuleComplex (A : Type) [Ring A] := CochainComplex (ModuleCat A) ℤ

private abbrev GroupComplex := CochainComplex AddCommGrpCat ℤ

private noncomputable abbrev singleModule (A : Type) [Ring A] :=
  HomologicalComplex.single (ModuleCat A) (ComplexShape.up ℤ)

private noncomputable def pre {P K : ModuleComplex A} (f : P ⟶ K) (Y : ModuleComplex A) :
    CochainComplex.HomComplex K Y ⟶ CochainComplex.HomComplex P Y where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z => (Cochain.ofHom f).comp z (zero_add n)
      map_zero' := Cochain.comp_zero _ (zero_add n)
      map_add' := fun x y => Cochain.comp_add _ x y (zero_add n) }
  comm' n m _ := by
    ext z
    exact δ_ofHom_comp f z m

private noncomputable def post (K : ModuleComplex A) {Y Z : ModuleComplex A} (f : Y ⟶ Z) :
    CochainComplex.HomComplex K Y ⟶ CochainComplex.HomComplex K Z where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z => z.comp (Cochain.ofHom f) (add_zero n)
      map_zero' := Cochain.zero_comp _ (add_zero n)
      map_add' := fun x y => Cochain.add_comp x y _ (add_zero n) }
  comm' n m _ := by
    ext z
    exact δ_comp_ofHom z f m

/-- Precomposition acts on cohomology by precomposition of cocycle representatives. -/
private lemma homology_pre {P K Y : ModuleComplex A} (f : P ⟶ K) (n : ℤ)
    (z : Cocycle K Y n) :
    homologyAddEquiv P Y n (homologyMap (pre f Y) n
      ((homologyAddEquiv K Y n).symm (CohomologyClass.mk z))) =
      CohomologyClass.mk (z.precomp f) := by
  let D₁ := leftHomologyData K Y n
  let D₂ := leftHomologyData P Y n
  let φ := (shortComplexFunctor _ _ n).map (pre f Y)
  let d : ShortComplex.LeftHomologyMapData φ D₁ D₂ :=
    { φK := AddCommGrpCat.ofHom
        { toFun := fun x => x.precomp f
          map_zero' := Cocycle.ext (Cochain.comp_zero _ (zero_add n))
          map_add' := fun x y => Cocycle.ext (Cochain.comp_add _ _ _ (zero_add n)) }
      φH := AddCommGrpCat.ofHom
        (CohomologyClass.descAddMonoidHom
          { toFun := fun x => CohomologyClass.mk (x.precomp f)
            map_zero' := by
              suffices (0 : Cocycle K Y n).precomp f = 0 by rw [this, CohomologyClass.mk_zero]
              exact Cocycle.ext (Cochain.comp_zero _ (zero_add n))
            map_add' := fun x y => by
              suffices (x + y).precomp f = x.precomp f + y.precomp f by rw [this, CohomologyClass.mk_add]
              exact Cocycle.ext (Cochain.comp_add _ _ _ (zero_add n)) }
          (by
            intro x hx
            rw [AddMonoidHom.mem_ker]
            change CohomologyClass.mk (x.precomp f) = 0
            rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ (n - 1) (by omega)] at *
            obtain ⟨y, hy⟩ := hx
            exact ⟨(Cochain.ofHom f).comp y (zero_add (n - 1)), by
              rw [δ_ofHom_comp, hy]
              rfl⟩))
      commi := rfl
      commf' := by
        ext x
        apply Cocycle.ext
        exact (δ_ofHom_comp f x n).symm
      commπ := rfl }
  have h := ConcreteCategory.congr_hom d.homologyMap_comm ((homologyAddEquiv K Y n).symm
    (CohomologyClass.mk z))
  change _ at h
  exact h.trans (congrArg (fun w => d.φH w)
    ((homologyAddEquiv K Y n).apply_symm_apply (CohomologyClass.mk z)))

private lemma quasiIso_pre_iff {P K Y : ModuleComplex A} (f : P ⟶ K) :
    QuasiIso (pre f Y) ↔
      ∀ n : ℤ, (∀ z : Cocycle K Y n, CohomologyClass.mk (z.precomp f) = 0 →
          CohomologyClass.mk z = 0) ∧
        ∀ w : Cocycle P Y n, ∃ z : Cocycle K Y n,
          CohomologyClass.mk (z.precomp f) = CohomologyClass.mk w := by
  rw [quasiIso_iff]
  apply forall_congr'
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  let e₁ := homologyAddEquiv K Y n
  let e₂ := homologyAddEquiv P Y n
  let F := e₂.toAddMonoidHom.comp ((homologyMap (pre f Y) n).hom.comp
    e₁.symm.toAddMonoidHom)
  have he (z : Cocycle K Y n) : F (CohomologyClass.mk z) =
      CohomologyClass.mk (z.precomp f) := homology_pre f n z
  change Function.Bijective (homologyMap (pre f Y) n) ↔ _
  have hb : Function.Bijective F ↔ Function.Bijective (homologyMap (pre f Y) n) := by
    change Function.Bijective (e₂ ∘ ((homologyMap (pre f Y) n) ∘ e₁.symm)) ↔ _
    exact (Function.Bijective.of_comp_iff' e₂.bijective _).trans
      (Function.Bijective.of_comp_iff _ e₁.symm.bijective)
  rw [← hb]
  rw [Function.Bijective, injective_iff_map_eq_zero F]
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun z hz => hi _ ((he z).trans hz), fun w => ?_⟩
    obtain ⟨v, hv⟩ := hs (CohomologyClass.mk w)
    obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective v
    exact ⟨z, (he z).symm.trans hv⟩
  · rintro ⟨hi, hs⟩
    constructor
    · intro v
      obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective v
      rw [he]
      exact hi z
    · intro v
      obtain ⟨w, rfl⟩ := CohomologyClass.mk_surjective v
      obtain ⟨z, hz⟩ := hs w
      exact ⟨CohomologyClass.mk z, (he z).trans hz⟩

/-- Exactness of the Hom complex into a single module gives a factorization along the
    next differential whenever a map kills the preceding differential. -/
private lemma exact_hom_to_projective (T : ModuleComplex A) (Q : ModuleCat A)
    (ht : ∀ n : ℤ,
      (CochainComplex.HomComplex T ((CochainComplex.singleFunctor (ModuleCat A) 0).obj Q)).ExactAt n)
    (p p' : ℤ) (hp' : p + 1 = p') (u : T.X p ⟶ Q) (hu : T.d (p - 1) p ≫ u = 0) :
    ∃ v : T.X p' ⟶ Q, T.d p p' ≫ v = u := by
  subst p'
  let z := Cocycle.toSingleMk u (n := -p) (q := 0) (by omega) (p - 1) (by omega) hu
  have he := (exactAt_iff'
    (CochainComplex.HomComplex T ((CochainComplex.singleFunctor (ModuleCat A) 0).obj Q))
    (-p - 1) (-p) (-p + 1) (by simp) (by simp)).mp (ht (-p))
  obtain ⟨w, hw⟩ := (ShortComplex.ab_exact_iff _).1 he z.1 (z.δ_eq_zero _)
  exact (Cocycle.toSingleMk_mem_coboundaries_iff u _ _ _ hu (p + 1) rfl).mp
    ⟨-p - 1, by omega, w, hw⟩

private lemma single_cocycle_zero {Q : ModuleCat A} {P : ModuleComplex A}
    {p q n : ℤ} (h : p + n = q) (hp : IsZero (P.X p))
    (z : Cocycle P ((CochainComplex.singleFunctor (ModuleCat A) q).obj Q) n) : z = 0 := by
  obtain ⟨u, hu, rfl⟩ := Cocycle.toSingleMk_surjective z p h (p - 1) (by omega)
  have he : u = 0 := hp.eq_of_src _ _
  subst u
  simp

private lemma quasiIso_pre_single {G Q : ModuleCat A} {P : ModuleComplex A} [P.IsStrictlyLE 0]
    (e : P ⟶ (CochainComplex.singleFunctor (ModuleCat A) 0).obj G) [Epi (e.f 0)]
    (hdesc : ∀ (u : P.X 0 ⟶ Q), P.d (-1) 0 ≫ u = 0 → ∃ v, e.f 0 ≫ v = u)
    (hneg : ∀ p : ℤ, p < 0 → ∀ u : P.X p ⟶ Q, P.d (p - 1) p ≫ u = 0 →
      ∃ v : P.X (p + 1) ⟶ Q, P.d p (p + 1) ≫ v = u)
    (q : ℤ) : QuasiIso (pre e ((CochainComplex.singleFunctor (ModuleCat A) q).obj Q)) := by
  rw [quasiIso_pre_iff]
  intro n
  let p := q - n
  have hp : p + n = q := by dsimp [p]; omega
  by_cases hp0 : p = 0
  · have hp' : 0 + n = q := by omega
    have hz {L : ModuleComplex A} [L.IsStrictlyLE 0] (u : L.X 0 ⟶ Q)
        (hu : L.d (-1) 0 ≫ u = 0) :
        CohomologyClass.mk (Cocycle.toSingleMk u hp' (-1) (by norm_num) hu) = 0 ↔
          u = 0 := by
      rw [CohomologyClass.mk_eq_zero_iff, Cocycle.toSingleMk_mem_coboundaries_iff
        _ _ _ _ _ 1 (by norm_num)]
      constructor
      · rintro ⟨v, rfl⟩
        rw [(L.isZero_of_isStrictlyLE 0 1 (by norm_num)).eq_of_tgt (L.d 0 1) 0, zero_comp]
      · rintro rfl
        exact ⟨0, by simp⟩
    constructor
    · intro z hz'
      obtain ⟨u, hu, rfl⟩ := Cocycle.toSingleMk_surjective z 0 hp' (-1) (by norm_num)
      rw [← Cocycle.toSingleMk_precomp] at hz'
      exact (hz _ hu).2 ((cancel_epi (e.f 0)).mp (by simpa using (hz _ _).1 hz'))
    · intro z
      obtain ⟨u, hu, rfl⟩ := Cocycle.toSingleMk_surjective z 0 hp' (-1) (by norm_num)
      obtain ⟨v, hv⟩ := hdesc u hu
      have hv' : ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G).d (-1) 0 ≫ v = 0 := by simp
      refine ⟨Cocycle.toSingleMk v hp' (-1) (by norm_num) hv', ?_⟩
      rw [← Cocycle.toSingleMk_precomp]
      congr
  · have hs (z : Cocycle ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G)
        ((CochainComplex.singleFunctor (ModuleCat A) q).obj Q) n) : z = 0 :=
      single_cocycle_zero hp (isZero_single_obj_X _ _ _ _ hp0) z
    constructor
    · intro z _
      rw [hs z, CohomologyClass.mk_zero]
    · intro w
      refine ⟨0, ?_⟩
      have hpz : (0 : Cocycle ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G)
          ((CochainComplex.singleFunctor (ModuleCat A) q).obj Q) n).precomp e = 0 :=
        Cocycle.ext (Cochain.comp_zero _ (zero_add n))
      rw [hpz, CohomologyClass.mk_zero, eq_comm]
      by_cases hlt : p < 0
      · obtain ⟨u, hu, rfl⟩ := Cocycle.toSingleMk_surjective w p hp (p - 1) (by omega)
        rw [CohomologyClass.mk_eq_zero_iff,
          Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ (p + 1) rfl]
        exact hneg p hlt u hu
      · rw [single_cocycle_zero hp (P.isZero_of_isStrictlyLE 0 p (by omega)) w,
          CohomologyClass.mk_zero]


/-- Keep the terms in the selected degrees and put zero in the other degrees. -/
private noncomputable abbrev cutX (Y : ModuleComplex A) (s : ℤ → Prop) [DecidablePred s] (i : ℤ) :
    ModuleCat A := if s i then Y.X i else 0

private noncomputable def cutIso (Y : ModuleComplex A) (s : ℤ → Prop) [DecidablePred s]
    {i : ℤ} (hi : s i) : cutX Y s i ≅ Y.X i := eqToIso (if_pos hi)

private noncomputable abbrev cut (Y : ModuleComplex A) (s : ℤ → Prop) [DecidablePred s] :
    ModuleComplex A where
  X := cutX Y s
  d i j := if h : s i ∧ s j then (cutIso Y s h.1).hom ≫ Y.d i j ≫ (cutIso Y s h.2).inv
    else 0
  shape i j hij := by
    split
    · rw [Y.shape i j hij, zero_comp, comp_zero]
    · rfl
  d_comp_d' i j k _ _ := by
    split
    · split
      · simp
      · simp
    · simp

private lemma cut_d (Y : ModuleComplex A) (s : ℤ → Prop) [DecidablePred s]
    {i j : ℤ} (hi : s i) (hj : s j) :
    (cut Y s).d i j = (cutIso Y s hi).hom ≫ Y.d i j ≫ (cutIso Y s hj).inv := by
  exact dif_pos ⟨hi, hj⟩

private lemma cut_isZero (Y : ModuleComplex A) (s : ℤ → Prop) [DecidablePred s] {i : ℤ}
    (hi : ¬ s i) : IsZero ((cut Y s).X i) := by
  change IsZero (if s i then Y.X i else 0)
  rw [if_neg hi]
  exact Limits.isZero_zero _

private noncomputable def reindex (T : ModuleComplex A) : ModuleComplex A where
  X i := T.X (i - 1)
  d i j := T.d (i - 1) (j - 1)
  shape i j h := T.shape _ _ (by simp at h ⊢; omega)
  d_comp_d' i j k _ _ := T.d_comp_d _ _ _

/-- The projective resolution formed from the negative degrees of a complete resolution,
    with degree −1 moved to degree 0. -/
private noncomputable abbrev resolution (T : ModuleComplex A) : ModuleComplex A :=
  cut (reindex T) (fun i => i ≤ 0)

private noncomputable abbrev resolutionIso (T : ModuleComplex A) {i : ℤ} (hi : i ≤ 0) :
    (resolution T).X i ≅ T.X (i - 1) := cutIso (reindex T) (fun i => i ≤ 0) hi

private lemma resolution_d (T : ModuleComplex A) {i j : ℤ} (hi : i ≤ 0) (hj : j ≤ 0) :
    (resolution T).d i j =
      (resolutionIso T hi).hom ≫ T.d (i - 1) (j - 1) ≫ (resolutionIso T hj).inv :=
  cut_d (reindex T) (fun i => i ≤ 0) hi hj

private instance (T : ModuleComplex A) : (resolution T).IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  exact fun _ h => cut_isZero _ _ (not_le_of_gt h)

private lemma resolution_projective (T : ModuleComplex A) (hT : ∀ i, Projective (T.X i)) (i : ℤ) :
    Projective ((resolution T).X i) := by
  by_cases hi : i ≤ 0
  · have := hT (i - 1)
    exact Projective.of_iso (resolutionIso T hi).symm (hT (i - 1))
  · exact (cut_isZero (reindex T) (fun i => i ≤ 0) hi).projective

private lemma resolution_exact (T : ModuleComplex A) (hT : ∀ i, T.ExactAt i)
    (i : ℤ) (hi : i < 0) : (resolution T).ExactAt i := by
  have h₀ : i - 1 ≤ 0 := by omega
  have h₁ : i ≤ 0 := by omega
  have h₂ : i + 1 ≤ 0 := by omega
  let e : (resolution T).sc' (i - 1) i (i + 1) ≅ T.sc' (i - 1 - 1) (i - 1) (i + 1 - 1) :=
    ShortComplex.isoMk (resolutionIso T h₀) (resolutionIso T h₁) (resolutionIso T h₂)
      (by change _ ≫ T.d _ _ = (resolution T).d _ _ ≫ _
          rw [resolution_d T h₀ h₁]
          simp)
      (by change _ ≫ T.d _ _ = (resolution T).d _ _ ≫ _
          rw [resolution_d T h₁ h₂]
          simp)
  exact (exactAt_iff' _ _ _ _ (by simp) (by simp)).2 <|
    (ShortComplex.exact_iff_of_iso e).2 <|
      (exactAt_iff' _ _ _ _ (by simp) (by simp)).1 (hT (i - 1))

private noncomputable def aug (T : ModuleComplex A) {G : ModuleCat A} (e : G ≅ T.cycles 0) :
    (resolution T).X 0 ⟶ G :=
  (resolutionIso T (i := 0) le_rfl).hom ≫ T.toCycles (-1) 0 ≫ e.inv

private lemma aug_zero (T : ModuleComplex A) {G : ModuleCat A} (e : G ≅ T.cycles 0) :
    (resolution T).d (-1) 0 ≫ aug T e = 0 := by
  rw [resolution_d T (by norm_num) le_rfl]
  simp [aug, d_toCycles_assoc]

private noncomputable def augmentation (T : ModuleComplex A) {G : ModuleCat A} (e : G ≅ T.cycles 0) :
    resolution T ⟶ (singleModule A 0).obj G :=
  mkHomToSingle (aug T e) (fun i (hi : i + 1 = 0) => by
    obtain rfl : i = -1 := by omega
    exact aug_zero T e)

private lemma augmentation_f (T : ModuleComplex A) {G : ModuleCat A} (e : G ≅ T.cycles 0) :
    (augmentation T e).f 0 = aug T e ≫ (singleObjXSelf (.up ℤ) 0 G).inv :=
  mkHomToSingle_f _ _

private lemma aug_epi (T : ModuleComplex A) (hT : T.ExactAt 0) {G : ModuleCat A} (e : G ≅ T.cycles 0) :
    Epi (aug T e) := by
  have h : Epi (T.sc' (-1) 0 1).toCycles :=
    ((exactAt_iff' T (-1) 0 1 (by simp) (by simp)).1 hT).epi_toCycles
  have : Epi (T.toCycles (-1) 0) := by
    let j := T.cyclesIsoSc' (-1) 0 1 (by simp) (by simp)
    have : Epi (T.toCycles (-1) 0 ≫ j.hom) := by
      change Epi (T.toCycles (-1) 0 ≫ (T.cyclesIsoSc' (-1) 0 1 _ _).hom)
      rw [T.toCycles_cyclesIsoSc'_hom]
      exact h
    have hj : (T.toCycles (-1) 0 ≫ j.hom) ≫ j.inv = T.toCycles (-1) 0 := by simp
    rw [← hj]
    infer_instance
  unfold aug
  infer_instance

private lemma aug_exact (T : ModuleComplex A) (hT : T.ExactAt (-1))
    {G : ModuleCat A} (e : G ≅ T.cycles 0) :
    (ShortComplex.mk ((resolution T).d (-1) 0) (aug T e) (aug_zero T e)).Exact := by
  let s := ShortComplex.mk ((resolution T).d (-1) 0) (aug T e) (aug_zero T e)
  let t := T.sc' (-1 - 1) (0 - 1) 0
  let i₁ := resolutionIso T (i := -1) (by norm_num)
  let i₂ := resolutionIso T (i := 0) le_rfl
  let f : s ⟶ t :=
    { τ₁ := i₁.hom
      τ₂ := i₂.hom
      τ₃ := e.hom ≫ T.iCycles 0
      comm₁₂ := by
        change i₁.hom ≫ T.d (-1 - 1) (0 - 1) = (resolution T).d (-1) 0 ≫ i₂.hom
        rw [resolution_d T (by norm_num) le_rfl]
        change i₁.hom ≫ T.d (-1 - 1) (0 - 1) =
          (i₁.hom ≫ T.d (-1 - 1) (0 - 1) ≫ i₂.inv) ≫ i₂.hom
        simp
      comm₂₃ := by
        change i₂.hom ≫ T.d (0 - 1) 0 =
          (i₂.hom ≫ T.toCycles (-1) 0 ≫ e.inv) ≫ e.hom ≫ T.iCycles 0
        simp only [assoc, Iso.inv_hom_id_assoc, toCycles_i]
        rfl }
  have : Epi f.τ₁ := inferInstanceAs (Epi i₁.hom)
  have : IsIso f.τ₂ := inferInstanceAs (IsIso i₂.hom)
  have : Mono f.τ₃ := inferInstanceAs (Mono (e.hom ≫ T.iCycles 0))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).2 <|
    (exactAt_iff' T (-1 - 1) (0 - 1) 0 (by simp) (by simp)).1 hT

private lemma resolution_exact_hom (T : ModuleComplex A) (Q : ModuleCat A)
    (hT : ∀ n : ℤ, (CochainComplex.HomComplex T ((singleModule A 0).obj Q)).ExactAt n)
    (p : ℤ) (hp : p < 0) (u : (resolution T).X p ⟶ Q)
    (hu : (resolution T).d (p - 1) p ≫ u = 0) :
    ∃ v : (resolution T).X (p + 1) ⟶ Q, (resolution T).d p (p + 1) ≫ v = u := by
  have h₀ : p - 1 ≤ 0 := by omega
  have h₁ : p ≤ 0 := by omega
  have h₂ : p + 1 ≤ 0 := by omega
  have hz : T.d (p - 1 - 1) (p - 1) ≫ (resolutionIso T h₁).inv ≫ u = 0 := by
    rw [← cancel_epi (resolutionIso T h₀).hom, comp_zero]
    rw [resolution_d T h₀ h₁, assoc] at hu
    exact hu
  obtain ⟨v, hv⟩ := exact_hom_to_projective T Q hT (p - 1) (p + 1 - 1) (by omega)
    ((resolutionIso T h₁).inv ≫ u) hz
  refine ⟨(resolutionIso T h₂).hom ≫ v, ?_⟩
  rw [resolution_d T h₁ h₂]
  simp only [assoc, Iso.inv_hom_id_assoc, hv, Iso.hom_inv_id_assoc]

private lemma augmentation_quasiIso (T : ModuleComplex A) (hT : ∀ i, T.ExactAt i)
    {G : ModuleCat A} (e : G ≅ T.cycles 0) : QuasiIso (augmentation T e) := by
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = 0
  · subst i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let R := resolution T
    let a := augmentation T e
    let s := ShortComplex.mk (R.d (-1) 0) (aug T e) (aug_zero T e)
    have : Epi s.g := aug_epi T (hT 0) e
    let h₁ := R.opcyclesIsCokernel (-1) 0 (by simp)
    let h₂ := (aug_exact T (hT (-1)) e).gIsCokernel
    let e₀ : R.opcycles 0 ≅ G := h₁.coconePointUniqueUpToIso h₂
    have he₀ : R.pOpcycles 0 ≫ e₀.hom = aug T e :=
      h₁.comp_coconePointUniqueUpToIso_hom h₂ WalkingParallelPair.one
    let e₁ := R.isoHomologyι 0 1 (by simp)
      ((R.isZero_of_isStrictlyLE 0 1 (by norm_num)).eq_of_tgt (R.d 0 1) 0)
    let e₂ := singleObjHomologySelfIso (.up ℤ) 0 G
    have he : homologyMap a 0 ≫ e₂.hom = e₁.hom ≫ e₀.hom := by
      rw [← cancel_epi (R.homologyπ 0)]
      change R.homologyπ 0 ≫ homologyMap a 0 ≫ e₂.hom =
        R.homologyπ 0 ≫ R.homologyι 0 ≫ e₀.hom
      have hn := homologyπ_naturality_assoc a (0 : ℤ) e₂.hom
      rw [hn, homology_π_ι_assoc, he₀]
      change cyclesMap a 0 ≫ ((singleModule A 0).obj G).homologyπ 0 ≫
        (singleObjHomologySelfIso (.up ℤ) 0 G).hom = _
      have h := homologyπ_singleObjHomologySelfIso_hom (.up ℤ) 0 G
      erw [h, singleObjCyclesSelfIso_hom, cyclesMap_i_assoc]
      change _ ≫ (augmentation T e).f 0 ≫ _ = _
      rw [augmentation_f]
      simp only [assoc, Iso.inv_hom_id, comp_id]
      rfl
    change IsIso (homologyMap a 0)
    have : IsIso (homologyMap a 0 ≫ e₂.hom) := he ▸ inferInstance
    exact IsIso.of_isIso_comp_right (homologyMap a 0) e₂.hom
  · apply (quasiIsoAt_iff_exactAt _ _ ?_).2 (exactAt_single_obj _ _ _ _ hi)
    by_cases hlt : i < 0
    · exact resolution_exact T hT i hlt
    · exact ShortComplex.exact_of_isZero_X₂ _ ((resolution T).isZero_of_isStrictlyLE 0 i (by omega))


private lemma post_comp (K : ModuleComplex A) {Y Z W : ModuleComplex A} (f : Y ⟶ Z) (g : Z ⟶ W) :
    post K (f ≫ g) = post K f ≫ post K g := by
  ext n x
  change Cochain K Y n at x
  change x.comp (Cochain.ofHom (f ≫ g)) (add_zero n) =
    (x.comp (Cochain.ofHom f) (add_zero n)).comp (Cochain.ofHom g) (add_zero n)
  rw [Cochain.ofHom_comp]
  exact (Cochain.comp_assoc_of_third_is_zero_cochain x (Cochain.ofHom f)
    (Cochain.ofHom g) (add_zero n)).symm

private noncomputable def postFunctor (K : ModuleComplex A) : ModuleComplex A ⥤ GroupComplex where
  obj Y := CochainComplex.HomComplex K Y
  map := post K
  map_id Y := by
    ext n x
    change Cochain K Y n at x
    change x.comp (Cochain.ofHom (𝟙 Y)) (add_zero n) = x
    simp
  map_comp := post_comp K

private instance (K : ModuleComplex A) : (postFunctor K).PreservesZeroMorphisms where
  map_zero Y Z := by
    ext n x
    change x.comp (Cochain.ofHom (0 : Y ⟶ Z)) (add_zero n) = 0
    rw [Cochain.ofHom_zero]
    exact Cochain.comp_zero _ (add_zero n)

private noncomputable def preNat {P K : ModuleComplex A} (f : P ⟶ K) :
    postFunctor K ⟶ postFunctor P where
  app Y := pre f Y
  naturality {Y Z} g := by
    ext n x
    exact (Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom f) x
      (Cochain.ofHom g) (add_zero n)).symm

/-- Taking the Hom complex in the target variable preserves degreewise split exact sequences. -/
private lemma post_shortExact (K : ModuleComplex A) (Y : ShortComplex (ModuleComplex A))
    (hY : ∀ q : ℤ, (Y.map (eval _ _ q)).Splitting) :
    (Y.map (postFunctor K)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  let Z := (Y.map (postFunctor K)).map (eval _ _ n)
  change Z.ShortExact
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ab_exact_iff]
    intro x hx
    change Cochain K Y.X₂ n at x
    refine ⟨Cochain.mk (fun p q hpq => x.v p q hpq ≫ (hY q).r), ?_⟩
    apply Cochain.ext
    intro p q hpq
    change x.comp (Cochain.ofHom Y.g) (add_zero n) = 0 at hx
    have hz : x.v p q hpq ≫ Y.g.f q = 0 := by
      simpa only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.zero_v] using
        Cochain.congr_v hx p q hpq
    let r : Y.X₂.X q ⟶ Y.X₁.X q := (hY q).r
    let s : Y.X₃.X q ⟶ Y.X₂.X q := (hY q).s
    have hsplit : r ≫ Y.f.f q + Y.g.f q ≫ s = 𝟙 (Y.X₂.X q) := (hY q).id
    have hid := congrArg (fun u => x.v p q hpq ≫ u) hsplit
    change ((Cochain.mk (fun p q hpq => x.v p q hpq ≫ (hY q).r)).comp
      (Cochain.ofHom Y.f) (add_zero n)).v p q hpq = _
    rw [comp_add, ← assoc, ← assoc, hz, zero_comp, add_zero, comp_id] at hid
    simpa only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.mk_v] using hid
  · rw [AddCommGrpCat.mono_iff_injective]
    intro x y hxy
    change Cochain K Y.X₁ n at x y
    apply Cochain.ext
    intro p q hpq
    have : Mono (Y.f.f q) := (hY q).mono_f
    apply (cancel_mono (Y.f.f q)).1
    change x.comp (Cochain.ofHom Y.f) (add_zero n) =
      y.comp (Cochain.ofHom Y.f) (add_zero n) at hxy
    simpa only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v] using Cochain.congr_v hxy p q hpq
  · rw [AddCommGrpCat.epi_iff_surjective]
    intro x
    change Cochain K Y.X₃ n at x
    refine ⟨Cochain.mk (fun p q hpq => x.v p q hpq ≫ (hY q).s), ?_⟩
    apply Cochain.ext
    intro p q hpq
    change ((Cochain.mk (fun p q hpq => x.v p q hpq ≫ (hY q).s)).comp
      (Cochain.ofHom Y.g) (add_zero n)).v p q hpq = _
    rw [Cochain.comp_zero_cochain_v, Cochain.mk_v, Cochain.ofHom_v]
    let s : Y.X₃.X q ⟶ Y.X₂.X q := (hY q).s
    have hs : s ≫ Y.g.f q = 𝟙 (Y.X₃.X q) := (hY q).s_g
    change (x.v p q hpq ≫ s) ≫ Y.g.f q = _
    rw [assoc, hs, comp_id]

private noncomputable abbrev tail (Y : ModuleComplex A) (a : ℤ) : ModuleComplex A :=
  cut Y (fun i => a < i)

private noncomputable def tailIn (Y : ModuleComplex A) (a : ℤ) : tail Y a ⟶ Y where
  f i := if hi : a < i then (cutIso Y (fun j => a < j) hi).hom else 0
  comm' i j hij := by
    by_cases hi : a < i
    · have hj : a < j := by change i + 1 = j at hij; omega
      rw [dif_pos hi, dif_pos hj, cut_d Y (fun j => a < j) hi hj]
      simp
    · exact (cut_isZero Y (fun j => a < j) hi).eq_of_src _ _

private noncomputable def tailProj (Y : ModuleComplex A) (a : ℤ) [Y.IsStrictlyGE a] :
    Y ⟶ (singleModule A a).obj (Y.X a) :=
  mkHomToSingle (𝟙 _) (fun i (hi : (ComplexShape.up ℤ).Rel i a) => by
    change i + 1 = a at hi
    exact (Y.isZero_of_isStrictlyGE a i (by omega)).eq_of_src _ _)

/-- The quotient by the terms above the lower bound is concentrated at the lower bound. -/
private noncomputable def tailSequence (Y : ModuleComplex A) (a : ℤ) [Y.IsStrictlyGE a] :
    ShortComplex (ModuleComplex A) :=
  ShortComplex.mk (tailIn Y a) (tailProj Y a) (by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i = a
    · subst i
      exact (cut_isZero Y (fun j => a < j) (lt_irrefl a)).eq_of_src _ _
    · exact (isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _)

private noncomputable def tailSplitting (Y : ModuleComplex A) (a : ℤ) [Y.IsStrictlyGE a] (q : ℤ) :
    ((tailSequence Y a).map (eval _ _ q)).Splitting := by
  by_cases hq : q = a
  · subst q
    apply ShortComplex.Splitting.ofIsZeroOfIsIso
    · exact cut_isZero Y (fun j => a < j) (lt_irrefl a)
    · change IsIso ((tailProj Y a).f a)
      rw [tailProj, mkHomToSingle_f, id_comp]
      infer_instance
  · by_cases hlt : a < q
    · apply ShortComplex.Splitting.ofIsIsoOfIsZero
      · change IsIso ((tailIn Y a).f q)
        change IsIso (if h : a < q then (cutIso Y (fun j => a < j) h).hom else 0)
        rw [dif_pos hlt]
        infer_instance
      · exact isZero_single_obj_X (.up ℤ) _ _ _ hq
    · apply ShortComplex.Splitting.ofIsZeroOfIsIso
      · exact cut_isZero Y (fun j => a < j) hlt
      · let Z := (tailSequence Y a).map (eval _ _ q)
        exact (Y.isZero_of_isStrictlyGE a q (by omega)).isIso
          (isZero_single_obj_X (.up ℤ) _ _ _ hq) Z.g


open ComposableArrows in
private lemma shortExact_quasiIso_middle {U V : ShortComplex GroupComplex} (f : U ⟶ V)
    (hU : U.ShortExact) (hV : V.ShortExact) (h₁ : QuasiIso f.τ₁) (h₃ : QuasiIso f.τ₃) :
    QuasiIso f.τ₂ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hprev : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
  have hnext : (ComplexShape.up ℤ).Rel n (n + 1) := by simp
  let row {W : ShortComplex GroupComplex} (hW : W.ShortExact) : ComposableArrows AddCommGrpCat 4 :=
    mk₄ (hW.δ (n - 1) n hprev) (homologyMap W.f n) (homologyMap W.g n) (hW.δ n (n + 1) hnext)
  have he {W : ShortComplex GroupComplex} (hW : W.ShortExact) : (row hW).Exact :=
    exact_of_δ₀ (hW.homology_exact₁ (n - 1) n hprev).exact_toComposableArrows
      (exact_of_δ₀ (hW.homology_exact₂ n).exact_toComposableArrows
        (hW.homology_exact₃ n (n + 1) hnext).exact_toComposableArrows)
  let m := HomologySequence.mapComposableArrows₂ f n
  let φ : row hU ⟶ row hV := homMk₄
    (homologyMap f.τ₃ (n - 1)) (homologyMap f.τ₁ n) (homologyMap f.τ₂ n) (homologyMap f.τ₃ n)
    (homologyMap f.τ₁ (n + 1))
    (HomologySequence.δ_naturality f hU hV _ _ hprev)
    (naturality' m 0 1) (naturality' m 1 2)
    (HomologySequence.δ_naturality f hU hV _ _ hnext)
  apply Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (he hU) (he hV) φ
  · change Epi (homologyMap f.τ₃ (n - 1))
    infer_instance
  · change IsIso (homologyMap f.τ₁ n)
    infer_instance
  · change IsIso (homologyMap f.τ₃ n)
    infer_instance
  · change Mono (homologyMap f.τ₁ (n + 1))
    infer_instance

private lemma quasiIso_pre_bounded {P K : ModuleComplex A} (f : P ⟶ K)
    (hs : ∀ (Q : ModuleCat A), Projective Q →
      ∀ q : ℤ, QuasiIso (pre f ((singleModule A q).obj Q)))
    (Y : ModuleComplex A) (hY : IsBoundedProjective Y) : QuasiIso (pre f Y) := by
  have aux (m : ℕ) (Y : ModuleComplex A) (a b : ℤ) [Y.IsStrictlyGE a] [Y.IsStrictlyLE b]
      (hb : b < a + m) (hP : ∀ i, Projective (Y.X i)) : QuasiIso (pre f Y) := by
    induction m generalizing Y a b with
    | zero =>
      have hz (i : ℤ) : IsZero (Y.X i) := by
        by_cases hi : i < a
        · exact Y.isZero_of_isStrictlyGE a i hi
        · exact Y.isZero_of_isStrictlyLE b i (by omega)
      have hz' {L : ModuleComplex A} {n : ℤ} (z : Cocycle L Y n) : z = 0 := by
        apply Cocycle.ext
        exact Cochain.ext _ _ (fun p q _ => (hz q).eq_of_tgt _ _)
      rw [quasiIso_pre_iff]
      intro n
      constructor
      · intro z _
        rw [hz' z, CohomologyClass.mk_zero]
      · intro z
        refine ⟨0, ?_⟩
        rw [hz' z, hz' ((0 : Cocycle K Y n).precomp f)]
    | succ m ih =>
      have : (tail Y a).IsStrictlyGE (a + 1) := (CochainComplex.isStrictlyGE_iff _ _).2
        (fun i hi => cut_isZero Y (fun j => a < j) (by omega))
      have : (tail Y a).IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ _).2 (by
        intro i hi
        by_cases h : a < i
        · exact (Y.isZero_of_isStrictlyLE b i hi).of_iso (cutIso Y (fun j => a < j) h)
        · exact cut_isZero Y (fun j => a < j) h)
      have ht (i : ℤ) : Projective ((tail Y a).X i) := by
        by_cases hi : a < i
        · exact Projective.of_iso (cutIso Y (fun j => a < j) hi).symm (hP i)
        · exact (cut_isZero Y (fun j => a < j) hi).projective
      let F := tailSequence Y a
      exact shortExact_quasiIso_middle (F.mapNatTrans (preNat f))
        (post_shortExact K F (tailSplitting Y a)) (post_shortExact P F (tailSplitting Y a))
        (ih (tail Y a) (a + 1) b (by omega) ht) (hs (Y.X a) (hP a) a)
  obtain ⟨⟨a, b, _, _⟩, hP⟩ := hY
  exact aux (b - a + 1).toNat Y a b (by omega) hP


private lemma quasiIso_pre_iff_homotopy {P K Y : ModuleComplex A} (f : P ⟶ K) :
    QuasiIso (pre f Y) ↔ ∀ n : ℤ,
      Function.Bijective (fun g : (HomotopyCategory.quotient _ _).obj K ⟶
          (HomotopyCategory.quotient _ _).obj (Y⟦n⟧) =>
        (HomotopyCategory.quotient (ModuleCat A) (.up ℤ)).map f ≫ g) := by
  rw [quasiIso_iff]
  apply forall_congr'
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  let H := HomotopyCategory.quotient (ModuleCat A) (.up ℤ)
  let e₁ := (homologyAddEquiv K Y n).trans (CohomologyClass.homAddEquiv (K := K) (L := Y) (n := n))
  let e₂ := (homologyAddEquiv P Y n).trans (CohomologyClass.homAddEquiv (K := P) (L := Y) (n := n))
  let h := homologyMap (pre f Y) n
  have hn (x : (CochainComplex.HomComplex K Y).homology n) : e₂ (h x) = H.map f ≫ e₁ x := by
    obtain ⟨z, hz⟩ := CohomologyClass.mk_surjective (homologyAddEquiv K Y n x)
    have hz' := homology_pre (Y := Y) f n z
    rw [hz, AddEquiv.symm_apply_apply] at hz'
    change CohomologyClass.homAddEquiv (K := P) (L := Y) (n := n) (homologyAddEquiv P Y n (h x)) =
      H.map f ≫ CohomologyClass.homAddEquiv (K := K) (L := Y) (n := n) (homologyAddEquiv K Y n x)
    rw [hz', ← hz]
    simp [CohomologyClass.homAddEquiv_apply, CohomologyClass.toHom_mk,
      Cocycle.equivHomShift_symm_precomp, H]
  have he : (e₂ ∘ (h ∘ e₁.symm)) =
      fun g => H.map f ≫ g := by
    funext g
    exact (hn (e₁.symm g)).trans (by rw [e₁.apply_symm_apply])
  change Function.Bijective h ↔ Function.Bijective (fun g => H.map f ≫ g)
  rw [← he]
  exact ((Function.Bijective.of_comp_iff' e₂.bijective _).trans
    (Function.Bijective.of_comp_iff _ e₁.symm.bijective)).symm

private lemma projective_source_comparison {P R K : ModuleComplex A} [P.IsKProjective] [R.IsKProjective]
    (e : P ⟶ K) (a : R ⟶ K) [QuasiIso e] [QuasiIso a] :
    ∃ i : (HomotopyCategory.quotient _ _).obj P ≅ (HomotopyCategory.quotient _ _).obj R,
      i.hom ≫ (HomotopyCategory.quotient _ _).map a = (HomotopyCategory.quotient _ _).map e := by
  let := HasDerivedCategory.standard (ModuleCat A)
  let H := HomotopyCategory.quotient (ModuleCat A) (.up ℤ)
  let D : HomotopyCategory (ModuleCat A) (.up ℤ) ⥤ DerivedCategory (ModuleCat A) :=
    DerivedCategory.Qh
  have isoMap {L M : ModuleComplex A} (f : L ⟶ M) [QuasiIso f] : IsIso (D.map (H.map f)) := by
    let j := DerivedCategory.quotientCompQhIso (ModuleCat A)
    have : IsIso (DerivedCategory.Q.map f) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat A) f).2 inferInstance
    have hh := DerivedCategory.quotientCompQhIso_hom_naturality f
    change D.map (H.map f) ≫ (j.hom.app M) = (j.hom.app L) ≫ DerivedCategory.Q.map f at hh
    have : IsIso (D.map (H.map f) ≫ j.hom.app M) := by
      rw [hh]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (j.hom.app M)
  have := isoMap a
  have := isoMap e
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P (H.obj R)).surjective
    (D.map (H.map e) ≫ inv (D.map (H.map a)))
  change D.map g = _ at hg
  have hh : g ≫ H.map a = H.map e :=
    (CochainComplex.IsKProjective.Qh_map_bijective P (H.obj K)).injective
      (by change D.map (g ≫ H.map a) = D.map (H.map e)
          rw [D.map_comp, hg]
          simp)
  have : IsIso (D.map g) := hg ▸ inferInstance
  obtain ⟨g', hg'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective R (H.obj P)).surjective
    (inv (D.map g))
  change D.map g' = _ at hg'
  refine ⟨⟨g, g', ?_, ?_⟩, hh⟩
  · apply (CochainComplex.IsKProjective.Qh_map_bijective P (H.obj P)).injective
    change D.map (g ≫ g') = D.map (𝟙 _)
    rw [D.map_comp, hg', D.map_id]
    simp
  · apply (CochainComplex.IsKProjective.Qh_map_bijective R (H.obj R)).injective
    change D.map (g' ≫ g) = D.map (𝟙 _)
    rw [D.map_comp, hg', D.map_id]
    simp

private lemma comparison {G : ModuleCat A} (hG : IsGorensteinProjective G)
    {P : ModuleComplex A} (e : P ⟶ (singleModule A 0).obj G) [P.IsStrictlyLE 0]
    [∀ i, Projective (P.X i)] [QuasiIso e] (Y : ModuleComplex A) (hY : IsBoundedProjective Y) :
    QuasiIso (pre e Y) := by
  obtain ⟨T, hp, ht, ⟨j⟩, hHom⟩ := hG
  let a := augmentation T j
  have : QuasiIso a := augmentation_quasiIso T ht j
  have : ∀ i, Projective ((resolution T).X i) := resolution_projective T hp
  have : (resolution T).IsKProjective := CochainComplex.isKProjective_of_projective _ 0
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective _ 0
  have ha : QuasiIso (pre a Y) := by
    apply quasiIso_pre_bounded a _ Y hY
    intro Q hQ q
    have : Epi (aug T j) := aug_epi T (ht 0) j
    have h : Epi (a.f 0) := by
      change Epi ((augmentation T j).f 0)
      rw [augmentation_f]
      exact epi_comp (aug T j) (singleObjXSelf (.up ℤ) 0 G).inv
    have hd (u : (resolution T).X 0 ⟶ Q) (hu : (resolution T).d (-1) 0 ≫ u = 0) :
        ∃ v, a.f 0 ≫ v = u := by
      obtain ⟨v, hv⟩ := (aug_exact T (ht (-1)) j).desc' u hu
      refine ⟨(singleObjXSelf (.up ℤ) 0 G).hom ≫ v, ?_⟩
      change (augmentation T j).f 0 ≫ _ = _
      rw [augmentation_f, assoc, Iso.inv_hom_id_assoc]
      exact hv
    exact @quasiIso_pre_single A _ G Q (resolution T) inferInstance a h hd
      (resolution_exact_hom T Q (hHom Q hQ)) q
  obtain ⟨i, hi⟩ := projective_source_comparison e a
  rw [quasiIso_pre_iff_homotopy]
  intro n
  have h := (quasiIso_pre_iff_homotopy (Y := Y) a).1 ha n
  let H := HomotopyCategory.quotient (ModuleCat A) (.up ℤ)
  have hh : Function.Bijective (fun g : H.obj (resolution T) ⟶ H.obj (Y⟦n⟧) => i.hom ≫ g) :=
    ⟨fun _ _ hg => (cancel_epi i.hom).1 hg, fun g => ⟨i.inv ≫ g, by simp⟩⟩
  convert hh.comp h using 1
  funext g
  change H.map e ≫ g = i.hom ≫ H.map a ≫ g
  rw [← hi, assoc]

end OMA.S_mo_382728

theorem OMA.solution : type_of% @OMA.S_mo_382728.main := by
  intro k _ A B _ _ _ _ _ _ G hG P ε hP hProj hε X hX _
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
  let F := forget₂ (ModuleCat Bᵐᵒᵖ) AddCommGrpCat
  apply (quasiIso_map_iff_of_preservesHomology (precompBimodule ε X) F).1
  change QuasiIso (pre ε X.complex)
  exact @comparison A _ G hG P ε hP hProj hε X.complex hX
