import OMAStatements.S_mo_466333

open OMA.S_mo_466333
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace CategoryTheory.Limits

universe u

private lemma mo_app_basic {X Y : Scheme} (f : X ⟶ Y)
    {A : Y.Opens} {B : X.Opens} (e : B ≤ f ⁻¹ᵁ A) (a : Γ(Y, A)) :
    X.basicOpen (f.appLE A B e a) = B ⊓ f ⁻¹ᵁ Y.basicOpen a := by
  have hh := f.appLE_map (U := A) (V := f ⁻¹ᵁ A) le_rfl (homOfLE e).op
  rw [Scheme.Hom.appLE_eq_app] at hh
  have he := ConcreteCategory.congr_hom hh a
  change X.presheaf.map (homOfLE e).op (f.app A a) = f.appLE A B e a at he
  rw [← he, Scheme.basicOpen_res, f.preimage_basicOpen]

private lemma mo_appTop {X Y : Scheme} (f : X ⟶ Y) :
    f.appTop = f.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) := by
  exact (f.appLE_eq_app (U := ⊤)).symm

private lemma mo_appLE_congr {X Y : Scheme} {f g : X ⟶ Y} (h : f = g)
    {A : Y.Opens} {B : X.Opens} (ef : B ≤ f ⁻¹ᵁ A) (eg : B ≤ g ⁻¹ᵁ A) :
    f.appLE A B ef = g.appLE A B eg := by
  subst g
  rfl

private lemma mo_equation {X : Scheme} {I : X.IdealSheafData}
    {W : X.affineOpens} {a : Γ(X, W.1)} (ha : IsLocalEquation I W a)
    {x : X} (hx : x ∈ W.1) :
    x ∈ X.basicOpen a ↔ x ∈ complement I := by
  have hh := Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) hx
  rw [ha.1, X.zeroLocus_span, X.zeroLocus_singleton] at hh
  change x ∈ (↑(X.basicOpen a) : Set X) ↔ x ∉ I.support
  simpa only [Set.mem_compl_iff, not_not] using not_congr hh |>.symm

private lemma mo_section_open {X : Scheme} {I : X.IdealSheafData}
    (hI : IsEffectiveCartier I) {V : X.Opens} {n : ℕ} (hn : 0 < n)
    {r : Γ((complement I : Scheme), ⊤)} (hr : IsSection I n r V) :
    (complement I).ι ⁻¹ᵁ V = (complement I : Scheme).basicOpen r := by
  let U := complement I
  ext x
  obtain ⟨W, a, hx, ha⟩ := hI (U.ι x)
  obtain ⟨t, ht, he⟩ := hr W a ha
  have hax : x ∈ (U : Scheme).basicOpen (U.ι.app W.1 a) := by
    rw [← U.ι.preimage_basicOpen]
    exact (mo_equation ha hx).2 x.2
  have ht' := congrArg (fun (O : X.Opens) => U.ι ⁻¹ᵁ O) ht
  change U.ι.app W.1 t =
    (U : Scheme).presheaf.map (homOfLE (le_top : U.ι ⁻¹ᵁ W.1 ≤ ⊤)).op r *
      (U.ι.app W.1 a) ^ n at he
  rw [U.ι.preimage_basicOpen, he, Scheme.basicOpen_mul, Scheme.basicOpen_res,
    Scheme.basicOpen_pow _ _ hn, U.ι.preimage_inf] at ht'
  have hp := SetLike.ext_iff.mp ht' x
  change (U.ι x ∈ W.1 ∧ x ∈ (U : Scheme).basicOpen r) ∧ x ∈ _ ↔
    U.ι x ∈ V ∧ U.ι x ∈ W.1 at hp
  change U.ι x ∈ V ↔ _
  tauto

private lemma mo_section_range_closed {Q U : Scheme} (p : Q ⟶ U) [IsSeparated p]
    (k : U ⟶ Q) (hk : k ≫ p = 𝟙 U) : IsClosed (Set.range k) := by
  letI : IsClosedImmersion (k ≫ p) := hk ▸ (inferInstance : IsClosedImmersion (𝟙 U))
  letI : IsClosedImmersion k := IsClosedImmersion.of_comp k p
  exact k.isClosedEmbedding.isClosed_range

private lemma mo_boundary {X P : Scheme} {I : X.IdealSheafData}
    (p : P ⟶ X) (q : P ⟶ Spec Γ((complement I : Scheme), ⊤))
    (k : (complement I : Scheme) ⟶ P) (hp : k ≫ p = (complement I).ι)
    (hq : k ≫ q = (complement I : Scheme).toSpecΓ)
    (hI : IsEffectiveCartier I) (ham : IsAmple I) :
    closure (Set.range k) ⊆ p ⁻¹' (complement I : Set X) := by
  let U := complement I
  let Y := Spec Γ((U : Scheme), ⊤)
  intro z hz
  obtain ⟨W, a, hw, ha⟩ := hI (p z)
  obtain ⟨V, n, r, hv, _, _, hn, hs⟩ := ham ⊤ (p z) (by trivial)
  obtain ⟨t, ht, he⟩ := hs W a ha
  let B := p ⁻¹ᵁ W.1
  let C := k ⁻¹ᵁ B
  let ρ := (Scheme.ΓSpecIso Γ((U : Scheme), ⊤)).inv r
  let T : Γ(P, B) := p.app W.1 t
  let A : Γ(P, B) := p.app W.1 a
  let R : Γ(P, B) := q.appLE ⊤ B (by simp) ρ
  have hc : C = U.ι ⁻¹ᵁ W.1 := by
    change k ⁻¹ᵁ p ⁻¹ᵁ W.1 = _
    rw [← Scheme.Hom.comp_preimage, hp]
  have pull (s : Γ(X, W.1)) :
      k.appLE B (U.ι ⁻¹ᵁ W.1) (by rw [← hc]) (p.app W.1 s) = U.ι.app W.1 s := by
    have hh := Scheme.Hom.appLE_comp_appLE k p W.1 B (U.ι ⁻¹ᵁ W.1)
      (by rfl) (by rw [← hc])
    rw [Scheme.Hom.appLE_eq_app, mo_appLE_congr hp _ (le_rfl), Scheme.Hom.appLE_eq_app] at hh
    exact ConcreteCategory.congr_hom hh s
  have pullR : k.appLE B (U.ι ⁻¹ᵁ W.1) (by rw [← hc]) R =
      (U : Scheme).presheaf.map (homOfLE le_top).op r := by
    have hh := Scheme.Hom.appLE_comp_appLE k q ⊤ B (U.ι ⁻¹ᵁ W.1)
      (by simp) (by rw [← hc])
    rw [hq] at hh
    have hh' := Scheme.Hom.appLE_map (U := (⊤ : Y.Opens))
      (V := (⊤ : (U : Scheme).Opens)) (f := (U : Scheme).toSpecΓ)
      (by rw [Scheme.Hom.preimage_top])
      (homOfLE (le_top : U.ι ⁻¹ᵁ W.1 ≤ ⊤)).op
    rw [← hh', ← mo_appTop, Scheme.toSpecΓ_appTop] at hh
    have hh'' := ConcreteCategory.congr_hom hh ρ
    have hi := ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ((U : Scheme), ⊤)).inv_hom_id r
    change (Scheme.ΓSpecIso Γ((U : Scheme), ⊤)).hom ρ = r at hi
    change k.appLE B (U.ι ⁻¹ᵁ W.1) _ R =
      (U : Scheme).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso Γ((U : Scheme), ⊤)).hom ρ) at hh''
    rwa [hi] at hh''
  let F : Γ(P, B) := T - R * A ^ n
  have zero : k.appLE B (U.ι ⁻¹ᵁ W.1) (by rw [← hc]) F = 0 := by
    dsimp only [F]
    rw [map_sub, map_mul, map_pow, pullR]
    change k.appLE B (U.ι ⁻¹ᵁ W.1) _ (p.app W.1 t) -
      _ * k.appLE B (U.ι ⁻¹ᵁ W.1) _ (p.app W.1 a) ^ n = 0
    rw [pull, pull, he, sub_self]
  have hzF : z ∉ P.basicOpen F := by
    apply closure_minimal _ (P.basicOpen F).isOpen.isClosed_compl hz
    rintro _ ⟨x, rfl⟩ hx
    have hx' : x ∈ U.ι ⁻¹ᵁ W.1 := by
      rw [← hc]
      exact P.basicOpen_le F hx
    have hh := mo_app_basic k (B := U.ι ⁻¹ᵁ W.1) (by rw [← hc]) F
    rw [zero, Scheme.basicOpen_zero] at hh
    have hx'' : x ∈ (⊥ : (U : Scheme).Opens) := hh ▸ ⟨hx', hx⟩
    exact hx''
  have hzT : z ∈ P.basicOpen T := by
    change z ∈ P.basicOpen (p.app W.1 t)
    rw [← p.preimage_basicOpen, ht]
    exact ⟨hv, hw⟩
  have hb := P.basicOpen_add_le F (R * A ^ n)
  have heq : F + R * A ^ n = T := sub_add_cancel _ _
  rw [heq, Scheme.basicOpen_mul, Scheme.basicOpen_pow _ _ hn] at hb
  have hzA : z ∈ P.basicOpen A := by
    rcases hb hzT with h | h
    · exact (hzF h).elim
    · exact h.2
  change p z ∈ U
  apply (mo_equation ha hw).1
  change z ∈ p ⁻¹ᵁ X.basicOpen a
  rw [p.preimage_basicOpen]
  exact hzA

private lemma mo_range_closed {X P : Scheme} (U : X.Opens)
    (p : P ⟶ X) [IsSeparated p] (k : (U : Scheme) ⟶ P) (hk : k ≫ p = U.ι)
    (hb : closure (Set.range k) ⊆ p ⁻¹' (U : Set X)) :
    IsClosed (Set.range k) := by
  let Q := pullback p U.ι
  let j : Q ⟶ P := pullback.fst p U.ι
  let m : Q ⟶ (U : Scheme) := pullback.snd p U.ι
  let l : (U : Scheme) ⟶ Q := pullback.lift k (𝟙 _) (by simpa using hk)
  have hlj : l ≫ j = k := pullback.lift_fst _ _ _
  have hlm : l ≫ m = 𝟙 _ := pullback.lift_snd _ _ _
  letI : IsOpenImmersion j := MorphismProperty.pullback_fst (P := @IsOpenImmersion) p U.ι inferInstance
  letI : IsSeparated m := inferInstanceAs (IsSeparated (pullback.snd p U.ι))
  have hl := mo_section_range_closed m l hlm
  have himg : j '' Set.range l = Set.range k := by
    have hpoint (x : U) : j (l x) = k x :=
      congrArg (fun (g : (U : Scheme) ⟶ P) => g x) hlj
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, (hpoint y).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨l y, ⟨y, rfl⟩, hpoint y⟩
  apply isClosed_of_closure_subset
  intro z hz
  have hmem : z ∈ Set.range j := by
    change z ∈ Set.range (pullback.fst p U.ι)
    rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    exact hb hz
  obtain ⟨y, rfl⟩ := hmem
  have hy : y ∈ closure (Set.range l) := by
    rw [j.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image, himg]
    exact hz
  rw [hl.closure_eq] at hy
  rw [← himg]
  exact ⟨y, hy, rfl⟩

private lemma mo_affine_preimage {X : Scheme} {U V : X.Opens} (h : V ≤ U)
    (hV : IsAffineOpen V) : IsAffineOpen (U.ι ⁻¹ᵁ V) := by
  let B := U.ι ⁻¹ᵁ V
  have hr : Set.range (B.ι ≫ U.ι) = Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨⟨x, h hx⟩, hx⟩, rfl⟩
  let e := IsOpenImmersion.isoOfRangeEq (B.ι ≫ U.ι) V.ι hr
  letI : IsAffine (V : Scheme) := hV
  exact IsAffine.of_isIso e.hom

theorem OMA.solution : type_of% @OMA.S_mo_466333.main := by
  classical
  intro A _ _ X f hf _ I hI ham
  let U := complement I
  let S := (U : Scheme)
  let Y := Spec Γ(S, ⊤)
  let s : S ⟶ Y := S.toSpecΓ
  let Z := Spec (CommRingCat.of A)
  let f' : X ⟶ Spec Γ(Z, ⊤) := f ≫ Z.toSpecΓ
  let g : Y ⟶ Spec Γ(Z, ⊤) := Spec.map (U.ι ≫ f).appTop
  have hcomm : U.ι ≫ f' = s ≫ g := by
    simpa [f', s, g, Category.assoc] using Scheme.toSpecΓ_naturality (U.ι ≫ f)
  let P := pullback f' g
  let p : P ⟶ X := pullback.fst f' g
  let q : P ⟶ Y := pullback.snd f' g
  let k : S ⟶ P := pullback.lift U.ι s hcomm
  have hp : k ≫ p = U.ι := pullback.lift_fst _ _ _
  have hq : k ≫ q = s := pullback.lift_snd _ _ _
  letI : IsProper f := hf
  haveI : IsProper f' := inferInstanceAs (IsProper (f ≫ Z.toSpecΓ))
  haveI : IsProper q := inferInstanceAs (IsProper (pullback.snd f' g))
  haveI : IsAffineHom g := isAffineHom_of_isAffine _
  haveI : IsSeparated p := inferInstanceAs (IsSeparated (pullback.fst f' g))
  have hb := mo_boundary p q k hp hq hI ham
  have hk := mo_range_closed U p k hp hb
  have hclosed : IsClosed (Set.range s) := by
    have himg := q.isClosedMap (Set.range k) hk
    have hset : q '' Set.range k = Set.range s := by
      have hh (x : S) : q (k x) = s x := congrArg (fun (v : S ⟶ Y) => v x) hq
      ext y
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, (hh x).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨k x, ⟨x, rfl⟩, hh x⟩
    rwa [hset] at himg
  let T : Set Γ(S, ⊤) := {r | IsAffineOpen (S.basicOpen r)}
  have hcover (y : Y) : ∃ r ∈ T, y ∈ PrimeSpectrum.basicOpen r := by
    by_cases hy : y ∈ Set.range s
    · obtain ⟨x, rfl⟩ := hy
      obtain ⟨V, n, r, hx, hVU, hV, hn, hr⟩ := ham U (U.ι x) x.2
      have hh := mo_section_open hI hn hr
      refine ⟨r, ?_, ?_⟩
      · change IsAffineOpen (S.basicOpen r)
        rw [← hh]
        exact mo_affine_preimage hVU hV
      · change x ∈ S.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen r
        rw [S.toSpecΓ_preimage_basicOpen, ← hh]
        exact hx
    · have hnh : (Set.range s)ᶜ ∈ nhds y := hclosed.isOpen_compl.mem_nhds hy
      obtain ⟨_, ⟨r, rfl⟩, hyr, hr⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp hnh
      refine ⟨r, ?_, hyr⟩
      change IsAffineOpen (S.basicOpen r)
      have hempty : S.basicOpen r = ⊥ := by
        rw [← S.toSpecΓ_preimage_basicOpen]
        apply bot_unique
        intro x hx
        exact hr hx ⟨x, rfl⟩
      rw [hempty]
      exact isAffineOpen_bot S
  apply isAffine_of_isAffineOpen_basicOpen T _ (fun r hr => hr)
  by_contra ht
  obtain ⟨m, hm, hTm⟩ := (Ideal.span T).exists_le_maximal ht
  let y : PrimeSpectrum Γ(S, ⊤) := ⟨m, hm.isPrime⟩
  obtain ⟨r, hr, hyr⟩ := hcover y
  exact hyr (hTm (Ideal.subset_span hr))
