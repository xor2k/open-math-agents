import OMAStatements.S_mo_373039
open OMA.S_mo_373039
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open HomogeneousLocalization TopologicalSpace Opposite
universe u

namespace ProjectiveQuotient

variable {I : Type u}

abbrev Z := ULift.{u} ℤ
abbrev R (I : Type u) := MvPolynomial I Z.{u}
abbrev G (I : Type u) := MvPolynomial.homogeneousSubmodule I Z.{u}
noncomputable instance : GradedAlgebra (G I) := MvPolynomial.gradedAlgebra

noncomputable abbrev P (I : Type u) := Proj (G I)

lemma hx (i : I) : (MvPolynomial.X i : R I) ∈ G I 1 :=
  MvPolynomial.isHomogeneous_X _ _

noncomputable def incl (i : I) :=
  Proj.awayι (G I) (MvPolynomial.X i) (hx i) Nat.one_pos

instance (i : I) : IsOpenImmersion (incl i) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι (G I) _ (hx i) Nat.one_pos))

noncomputable def ratio (i j : I) : Away (G I) (MvPolynomial.X i) :=
  Away.mk (G I) (hx i) 1 (MvPolynomial.X j) (hx j)

lemma ratio_self (i : I) : ratio i i = 1 := by
  apply val_injective
  simp [ratio, val_one]

noncomputable def zconst (z : Z.{u}) : G I 0 :=
  ⟨MvPolynomial.C z, MvPolynomial.isHomogeneous_C _ _⟩

lemma gen : Algebra.adjoin (G I 0) (Set.range (MvPolynomial.X : I → R I)) = ⊤ := by
  let B := Algebra.adjoin (G I 0) (Set.range (MvPolynomial.X : I → R I))
  let B' : Subalgebra Z.{u} (R I) :=
    { B.toSubsemiring with algebraMap_mem' := fun r => B.algebraMap_mem (zconst r) }
  have h : Algebra.adjoin Z.{u} (Set.range (MvPolynomial.X : I → R I)) ≤ B' :=
    Algebra.adjoin_le (fun _ hm => show _ ∈ B from Algebra.subset_adjoin hm)
  rw [MvPolynomial.adjoin_range_X] at h
  exact top_unique fun x _ => h (show x ∈ (⊤ : Subalgebra Z (R I)) from trivial)

lemma proj_cover (p : P I) : ∃ i : I, p ∈ (incl i).opensRange := by
  have hc := Proj.iSup_basicOpen_eq_top' (G I) (MvPolynomial.X : I → R I)
    (fun i => ⟨1, hx i⟩) gen
  have hm : p ∈ ⨆ i : I, Proj.basicOpen (G I) (MvPolynomial.X i) := by
    rw [hc]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hm
  refine ⟨i, ?_⟩
  change p ∈ (Proj.awayι (G I) _ (hx i) Nat.one_pos).opensRange
  rwa [Proj.opensRange_awayι]

noncomputable def eval {B : Type u} [CommRing B] (v : I → B) : R I →+* B :=
  MvPolynomial.eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom) v

@[simp] lemma eval_X {B : Type u} [CommRing B] (v : I → B) (i : I) :
    eval v (MvPolynomial.X i) = v i := by
  simp [eval]

noncomputable def ae {B : Type u} [CommRing B] (e : R I →+* B)
    {f : R I} (u : Bˣ) (hu : e f = u) : Away (G I) f →+* B :=
  (Localization.awayLift e f (hu.symm ▸ u.isUnit : IsUnit (e f))).comp (algebraMap (Away (G I) f) _)

lemma ae_mk {B : Type u} [CommRing B] (e : R I →+* B)
    {f : R I} {d : ℕ} (hf : f ∈ G I d) (u : Bˣ) (hu : e f = u)
    (k : ℕ) (p : R I) (hp : p ∈ G I (k • d)) :
    ae e u hu (Away.mk (G I) hf k p hp) = e p * ((↑u⁻¹ : B) ^ k) := by
  change Localization.awayLift e f (hu.symm ▸ u.isUnit) (Away.mk (G I) hf k p hp).val = _
  rw [Away.val_mk, Localization.awayLift_mk e f]
  · simp [hu]

noncomputable def ce {B : Type u} [CommRing B] (v : I → B) (i : I)
    (u : Bˣ) (hu : v i = u) : Away (G I) (MvPolynomial.X i) →+* B :=
  ae (eval v) u (by simpa using hu)

@[simp] lemma ce_ratio {B : Type u} [CommRing B] (v : I → B) (i j : I)
    (u : Bˣ) (hu : v i = u) : ce v i u hu (ratio i j) = v j * (↑u⁻¹ : B) := by
  rw [ce, ratio, ae_mk]
  simp

end ProjectiveQuotient

namespace ProjectiveQuotient

variable {I : Type u}

abbrev Γ (T : Scheme.{u}) := T.presheaf.obj (op ⊤)
abbrev pull {T S : Scheme.{u}} (f : T ⟶ S) : Γ S →+* Γ T := f.appTop.hom
abbrev pre {T S : Scheme.{u}} (f : T ⟶ S) (U : S.Opens) : T.Opens :=
  (Opens.map f.base).obj U

@[simp] lemma pull_comp {T S X : Scheme.{u}} (f : T ⟶ S) (g : S ⟶ X) (r : Γ X) :
    pull (f ≫ g) r = pull f (pull g r) := by
  change ConcreteCategory.hom (f ≫ g).appTop r = _
  rw [Scheme.Hom.comp_appTop]
  rfl

lemma restrict_unit {T : Scheme.{u}} (s : Γ T) :
    IsUnit (pull (T.basicOpen s).ι s) := by
  change IsUnit (ConcreteCategory.hom (T.basicOpen s).ι.appTop s)
  rw [Scheme.Opens.ι_appTop]
  have H := (T.toRingedSpace.isUnit_res_basicOpen s).map (T.basicOpen s).topIso.inv.hom
  change IsUnit (ConcreteCategory.hom
    (T.presheaf.map (homOfLE (show T.basicOpen s ≤ ⊤ from le_top)).op ≫ (T.basicOpen s).topIso.inv) s) at H
  rw [Scheme.Opens.topIso_inv] at H
  erw [← T.presheaf.map_comp] at H
  exact H

lemma pull_unit {T S : Scheme.{u}} (f : T ⟶ S) (s : Γ S)
    (h : ∀ t : T, f t ∈ S.basicOpen s) : IsUnit (pull f s) := by
  have hh : Set.range f ⊆ Set.range (S.basicOpen s).ι := by
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨f t, h t⟩, rfl⟩
  let k := IsOpenImmersion.lift (S.basicOpen s).ι f hh
  have hk : k ≫ (S.basicOpen s).ι = f := IsOpenImmersion.lift_fac _ _ _
  rw [← hk, pull_comp]
  exact (restrict_unit s).map (pull k)

noncomputable def fromRing (T : Scheme.{u}) {B : Type u} [CommRing B]
    (e : B →+* Γ T) : T ⟶ Spec (.of B) :=
  T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom e)

noncomputable def toRing {T : Scheme.{u}} {B : Type u} [CommRing B]
    (f : T ⟶ Spec (.of B)) : B →+* Γ T :=
  ((Scheme.ΓSpecIso (.of B)).inv ≫ f.appTop).hom

lemma fromRing_comp {T S : Scheme.{u}} {B : Type u} [CommRing B]
    (g : T ⟶ S) (e : B →+* Γ S) :
    g ≫ fromRing S e = fromRing T ((pull g).comp e) := by
  simp only [fromRing, Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rfl

@[simp] lemma toRing_fromRing (T : Scheme.{u}) {B : Type u} [CommRing B]
    (e : B →+* Γ T) : toRing (fromRing T e) = e := by
  simp [toRing, fromRing, Scheme.Hom.comp_appTop, Category.assoc]

@[simp] lemma fromRing_toRing {T : Scheme.{u}} {B : Type u} [CommRing B]
    (f : T ⟶ Spec (.of B)) : fromRing T (toRing f) = f := by
  apply ext_to_Spec
  exact congrArg CommRingCat.ofHom (toRing_fromRing T (toRing f))


noncomputable def chartPoly (i : I) :
    MvPolynomial I (G I 0) →ₐ[G I 0] Away (G I) (MvPolynomial.X i) :=
  MvPolynomial.aeval (ratio i)

lemma frac_prod [Fintype I] (i : I) (k : ℕ) (e : I → ℕ)
    (h : ∑ j, e j • (1 : ℕ) = k • 1) :
    Away.mk (G I) (hx i) k (∏ j, MvPolynomial.X j ^ e j)
      (h ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ => hx j) =
      ∏ j, ratio i j ^ e j := by
  apply val_injective
  let l : Away (G I) (MvPolynomial.X i) →+* Localization.Away (MvPolynomial.X i : R I) := algebraMap _ _
  change _ = l (∏ j, ratio i j ^ e j)
  rw [map_prod]
  have hpow (j : I) := map_pow l (ratio i j) (e j)
  simp only [hpow]
  change Localization.mk (S := Submonoid.powers (MvPolynomial.X i : R I)) (∏ j, MvPolynomial.X j ^ e j) ⟨(MvPolynomial.X i) ^ k, ⟨k, rfl⟩⟩ =
    ∏ j, (Localization.mk (S := Submonoid.powers (MvPolynomial.X i : R I)) (MvPolynomial.X j) ⟨(MvPolynomial.X i) ^ 1, ⟨1, rfl⟩⟩) ^ e j
  simp only [Localization.mk_pow]
  rw [Localization.mk_prod]
  congr 1
  apply Subtype.ext
  simp only [Submonoid.coe_finsetProd]
  change (MvPolynomial.X i : R I) ^ k = ∏ j, ((MvPolynomial.X i : R I) ^ 1) ^ e j
  simp only [pow_one, Finset.prod_pow_eq_pow_sum]
  congr 1
  simpa using h.symm

lemma chart_surj [Fintype I] (i : I) : Function.Surjective (chartPoly i) := by
  rw [← AlgHom.range_eq_top, ← top_le_iff]
  change ⊤ ≤ (chartPoly i).range.toSubmodule
  rw [← Away.span_mk_prod_pow_eq_top (hx i) MvPolynomial.X gen (fun _ => 1) hx,
    Submodule.span_le]
  rintro _ ⟨k, e, h, rfl⟩
  rw [frac_prod i k e h]
  change (∏ j, ratio i j ^ e j) ∈ (chartPoly i).range
  apply prod_mem
  intro j _
  refine ⟨MvPolynomial.X j ^ e j, ?_⟩
  simp [chartPoly]

noncomputable def zring : ℤ →+* G I 0 where
  toFun z := zconst (ULift.up z)
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C (ULift.up a) (ULift.up b))
  map_add' a b := Subtype.ext (map_add MvPolynomial.C (ULift.up a) (ULift.up b))

lemma zring_surj : Function.Surjective (zring (I := I)) := by
  intro r
  refine ⟨(MvPolynomial.constantCoeff r.1).down, Subtype.ext ?_⟩
  exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := r.1)).mpr r.2)).symm

lemma chart_ext [Fintype I] {B : Type u} [CommRing B] (i : I)
    {e f : Away (G I) (MvPolynomial.X i) →+* B}
    (h : ∀ j, e (ratio i j) = f (ratio i j)) : e = f := by
  have E : e.comp (chartPoly i).toRingHom = f.comp (chartPoly i).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      obtain ⟨z, rfl⟩ := zring_surj r
      have hh := DFunLike.congr_fun
        (RingHom.ext_int (e.comp ((algebraMap (G I 0) _).comp zring))
          (f.comp ((algebraMap (G I 0) _).comp zring))) z
      simpa [chartPoly] using hh
    · intro j
      simpa [chartPoly] using h j
  ext x
  obtain ⟨p, rfl⟩ := chart_surj i x
  exact DFunLike.congr_fun E p

lemma ce_awayMap {B : Type u} [CommRing B] (v : I → B) (i j : I)
    (a b : Bˣ) (ha : v i = a) (hb : v j = b) {f : R I}
    (hf : f = MvPolynomial.X i * MvPolynomial.X j)
    (hc : eval v f = ↑(a * b)) :
    (ae (eval v) (a * b) hc).comp (awayMap (G I) (hx j) hf) = ce v i a ha := by
  apply RingHom.ext
  intro x
  obtain ⟨k, p, hp, rfl⟩ := Away.mk_surjective (G I) (hx i) x
  rw [RingHom.comp_apply, awayMap_mk, ae_mk, ce, ae_mk]
  simp only [map_mul, map_pow, eval_X, hb, mul_inv_rev, Units.val_mul, mul_pow]
  calc
    eval v p * (b : B) ^ k * ((↑b⁻¹ : B) ^ k * (↑a⁻¹ : B) ^ k) =
        eval v p * (((b : B) * ↑b⁻¹) ^ k) * (↑a⁻¹ : B) ^ k := by rw [mul_pow]; ring
    _ = _ := by simp

noncomputable def localMap {T : Scheme.{u}} (v : I → Γ T) (i : I)
    (a : (Γ T)ˣ) (ha : v i = a) : T ⟶ P I :=
  fromRing T (ce v i a ha) ≫ incl i

lemma localMap_eq {T : Scheme.{u}} (v : I → Γ T) (i j : I)
    (a b : (Γ T)ˣ) (ha : v i = a) (hb : v j = b) :
    localMap v i a ha = localMap v j b hb := by
  let f : R I := MvPolynomial.X i * MvPolynomial.X j
  have hf : f = MvPolynomial.X i * MvPolynomial.X j := rfl
  have hf' : f = MvPolynomial.X j * MvPolynomial.X i := mul_comm _ _
  have hc : eval v f = ↑(a * b) := by simp [f, ha, hb]
  have hc' : eval v f = ↑(b * a) := by simpa [mul_comm b a] using hc
  have hl := ce_awayMap v i j a b ha hb hf hc
  have hr := ce_awayMap v j i b a hb ha hf' hc'
  have he : ae (eval v) (a * b) hc = ae (eval v) (b * a) hc' := by
    congr 1
    exact mul_comm _ _
  simp only [localMap, ← hl, ← hr, fromRing, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc, incl, Proj.SpecMap_awayMap_awayι]
  rw [he]

lemma ce_pull [Fintype I] {T S : Scheme.{u}} (g : T ⟶ S)
    (v : I → Γ S) (i : I) (a : (Γ S)ˣ) (ha : v i = a) :
    (pull g).comp (ce v i a ha) =
      ce (fun j => pull g (v j)) i (Units.map (pull g) a) (by simp [ha]) := by
  apply chart_ext i
  intro j
  rw [RingHom.comp_apply, ce_ratio, map_mul]
  have hh := ce_ratio (fun j => pull g (v j)) i j (Units.map (pull g) a) (by exact congrArg (pull g) ha)
  exact hh.symm

lemma localMap_pull [Fintype I] {T S : Scheme.{u}} (g : T ⟶ S)
    (v : I → Γ S) (i : I) (a : (Γ S)ˣ) (ha : v i = a) :
    g ≫ localMap v i a ha =
      localMap (fun j => pull g (v j)) i (Units.map (pull g) a) (by simp [ha]) := by
  simp only [localMap, ← Category.assoc, fromRing_comp, ce_pull]

noncomputable def unitOf {T : Scheme.{u}} (s : Γ T) :
    (Γ (T.basicOpen s).toScheme)ˣ := (restrict_unit s).unit

lemma unitOf_eq {T : Scheme.{u}} (s : Γ T) :
    pull (T.basicOpen s).ι s = ↑(unitOf s) := (restrict_unit s).unit_spec.symm

noncomputable def patch {T : Scheme.{u}} (v : I → Γ T) (i : I) :
    (T.basicOpen (v i)).toScheme ⟶ P I :=
  localMap (fun j => pull (T.basicOpen (v i)).ι (v j)) i (unitOf (v i)) (unitOf_eq (v i))

lemma patch_comp [Fintype I] {T X : Scheme.{u}} (v : I → Γ T) (i : I)
    (g : X ⟶ (T.basicOpen (v i)).toScheme) :
    g ≫ patch v i =
      localMap (fun j => pull (g ≫ (T.basicOpen (v i)).ι) (v j)) i
        (Units.map (pull g) (unitOf (v i))) (by simp [unitOf_eq (v i)]) := by
  simp only [patch, localMap_pull, pull_comp]

lemma localMap_congr {T : Scheme.{u}} (v w : I → Γ T) (i : I)
    (a b : (Γ T)ˣ) (ha : v i = a) (hb : w i = b) (h : v = w) :
    localMap v i a ha = localMap w i b hb := by
  subst w
  have hh : a = b := Units.ext (ha.symm.trans hb)
  subst b
  rfl

noncomputable def cover {T : Scheme.{u}} (v : I → Γ T)
    (H : ∀ t : T, ∃ i, t ∈ T.basicOpen (v i)) : T.OpenCover :=
  T.openCoverOfIsOpenCover (fun i => T.basicOpen (v i)) (by
    apply top_unique
    intro t _
    exact Opens.mem_iSup.mpr (H t))

noncomputable def pmap [Fintype I] {T : Scheme.{u}} (v : I → Γ T)
    (H : ∀ t : T, ∃ i, t ∈ T.basicOpen (v i)) : T ⟶ P I :=
  (cover v H).glueMorphisms (patch v) (by
    intro i j
    change I at i j
    let l := pullback.fst (T.basicOpen (v i)).ι (T.basicOpen (v j)).ι
    let r := pullback.snd (T.basicOpen (v i)).ι (T.basicOpen (v j)).ι
    change l ≫ patch v i = r ≫ patch v j
    have e : l ≫ (T.basicOpen (v i)).ι = r ≫ (T.basicOpen (v j)).ι := pullback.condition
    rw [patch_comp, patch_comp]
    refine (localMap_eq _ i j _ (Units.map (pull r) (unitOf (v j))) _ ?_).trans
      (localMap_congr _ _ j _ _ _ _ (by rw [e]))
    rw [e]
    simp [unitOf_eq (v j)])

@[simp] lemma patch_pmap [Fintype I] {T : Scheme.{u}} (v : I → Γ T)
    (H : ∀ t : T, ∃ i, t ∈ T.basicOpen (v i)) (i : I) :
    (T.basicOpen (v i)).ι ≫ pmap v H = patch v i :=
  (cover v H).ι_glueMorphisms _ _ i

lemma pmap_on [Fintype I] {T X : Scheme.{u}} (v : I → Γ T)
    (H : ∀ t : T, ∃ i, t ∈ T.basicOpen (v i)) (g : X ⟶ T) (i : I)
    (a : (Γ X)ˣ) (ha : pull g (v i) = a) :
    g ≫ pmap v H = localMap (fun j => pull g (v j)) i a ha := by
  have ho : pre g (T.basicOpen (v i)) = ⊤ := by
    have hh := Scheme.Hom.preimage_basicOpen_top g (v i)
    change pre g (T.basicOpen (v i)) = X.basicOpen (pull g (v i)) at hh
    rw [hh, ha]
    exact X.basicOpen_of_isUnit a.isUnit
  have hr : Set.range g ⊆ Set.range (T.basicOpen (v i)).ι := by
    rintro _ ⟨t, rfl⟩
    have ht : t ∈ pre g (T.basicOpen (v i)) := by rw [ho]; trivial
    exact ⟨⟨g t, ht⟩, rfl⟩
  let k := IsOpenImmersion.lift (T.basicOpen (v i)).ι g hr
  have hk : k ≫ (T.basicOpen (v i)).ι = g := IsOpenImmersion.lift_fac _ _ _
  calc
    g ≫ pmap v H = k ≫ patch v i := by rw [← patch_pmap v H i, ← Category.assoc, hk]
    _ = _ := by
      rw [patch_comp]
      exact localMap_congr _ _ _ _ _ _ _ (by rw [hk])

lemma fromRing_mem {T : Scheme.{u}} {B : Type u} [CommRing B]
    (e : B →+* Γ T) (r : B) (t : T) :
    fromRing T e t ∈ PrimeSpectrum.basicOpen r ↔ t ∈ T.basicOpen (e r) := by
  change T.toSpecΓ t ∈ PrimeSpectrum.basicOpen (e r) ↔ _
  have hh := T.toSpecΓ_preimage_basicOpen (e r)
  change pre T.toSpecΓ (PrimeSpectrum.basicOpen (e r)) = T.basicOpen (e r) at hh
  change t ∈ pre T.toSpecΓ (PrimeSpectrum.basicOpen (e r)) ↔ _
  rw [hh]

lemma localMap_mem {T : Scheme.{u}} (v : I → Γ T) (i j : I)
    (a : (Γ T)ˣ) (ha : v i = a) (t : T) :
    localMap v i a ha t ∈ (incl j).opensRange ↔ t ∈ T.basicOpen (v j) := by
  let f := fromRing T (ce v i a ha)
  change incl i (f t) ∈ (Proj.awayι (G I) _ (hx j) Nat.one_pos).opensRange ↔ _
  rw [Proj.opensRange_awayι]
  change f t ∈ pre (Proj.awayι (G I) _ (hx i) Nat.one_pos)
    (Proj.basicOpen (G I) (MvPolynomial.X j)) ↔ _
  have hh := Proj.awayι_preimage_basicOpen (G I) (hx i) Nat.one_pos (hx j) Nat.one_pos
  have hr : Away.isLocalizationElem (hx i) (hx j) = ratio i j := by
    apply val_injective
    simp [Away.isLocalizationElem, ratio]
  rw [hr] at hh
  change pre (Proj.awayι (G I) _ (hx i) Nat.one_pos) (Proj.basicOpen (G I) (MvPolynomial.X j)) =
    PrimeSpectrum.basicOpen (ratio i j) at hh
  rw [hh]
  refine (fromRing_mem (ce v i a ha) (ratio i j) t).trans ?_
  rw [ce_ratio, T.basicOpen_mul, T.basicOpen_of_isUnit (a⁻¹).isUnit, inf_top_eq]

lemma pmap_mem [Fintype I] {T : Scheme.{u}} (v : I → Γ T)
    (H : ∀ t : T, ∃ i, t ∈ T.basicOpen (v i)) (j : I) (t : T) :
    pmap v H t ∈ (incl j).opensRange ↔ t ∈ T.basicOpen (v j) := by
  obtain ⟨i, hi⟩ := H t
  let z : (T.basicOpen (v i)).toScheme := ⟨t, hi⟩
  have hp := congrArg (fun (f : (T.basicOpen (v i)).toScheme ⟶ P I) => f z) (patch_pmap v H i)
  change pmap v H t = patch v i z at hp
  rw [hp]
  unfold patch
  rw [localMap_mem]
  have hh := Scheme.Hom.preimage_basicOpen_top (T.basicOpen (v i)).ι (v j)
  change pre (T.basicOpen (v i)).ι (T.basicOpen (v j)) =
    (T.basicOpen (v i)).toScheme.basicOpen (pull (T.basicOpen (v i)).ι (v j)) at hh
  rw [← hh]
  rfl

lemma localMap_ratios {T : Scheme.{u}} (v w : I → Γ T) (i : I)
    (a b : (Γ T)ˣ) (ha : v i = a) (hb : w i = b)
    (h : localMap v i a ha = localMap w i b hb) (j : I) :
    v j * (↑a⁻¹ : Γ T) = w j * (↑b⁻¹ : Γ T) := by
  have he : fromRing T (ce v i a ha) = fromRing T (ce w i b hb) :=
    (cancel_mono (incl i)).mp h
  have hce := congrArg (fun f => toRing f (ratio i j)) he
  simpa only [toRing_fromRing, ce_ratio] using hce

lemma localMap_scale [Fintype I] {T : Scheme.{u}} (v : I → Γ T) (i : I)
    (a c : (Γ T)ˣ) (ha : v i = a) :
    localMap v i a ha =
      localMap (fun j => (c : Γ T) * v j) i (c * a) (by simp [ha]) := by
  unfold localMap
  congr 2
  apply chart_ext i
  intro j
  rw [ce_ratio, ce_ratio]
  simp only [Units.val_mul, mul_inv_rev]
  calc
    v j * (↑a⁻¹ : Γ T) = v j * ↑a⁻¹ * ((c : Γ T) * ↑c⁻¹) := by simp
    _ = _ := by ring

lemma pmap_scale [Fintype I] {T X : Scheme.{u}} (v : I → Γ X)
    (H : ∀ t : X, ∃ i, t ∈ X.basicOpen (v i)) (x y : T ⟶ X) (c : (Γ T)ˣ)
    (h : ∀ j, pull y (v j) = (c : Γ T) * pull x (v j)) :
    x ≫ pmap v H = y ≫ pmap v H := by
  apply Scheme.hom_ext_of_forall
  intro t
  obtain ⟨i, hi⟩ := H (x t)
  let U := T.basicOpen (pull x (v i))
  have hh := Scheme.Hom.preimage_basicOpen_top x (v i)
  change pre x (X.basicOpen (v i)) = U at hh
  have ht : t ∈ U := hh ▸ hi
  refine ⟨U, ht, ?_⟩
  obtain ⟨a, ha⟩ := restrict_unit (pull x (v i))
  let b := Units.map (pull U.ι).toMonoidHom c
  have ex : pull (U.ι ≫ x) (v i) = a := by simpa only [pull_comp] using ha.symm
  have ey : pull (U.ι ≫ y) (v i) = ↑(b * a) := by
    rw [pull_comp, h, map_mul]
    change pull U.ι ↑c * pull U.ι (pull x (v i)) = pull U.ι ↑c * ↑a
    exact congrArg (fun r => pull U.ι ↑c * r) ex
  rw [← Category.assoc, ← Category.assoc, pmap_on v H _ i a ex, pmap_on v H _ i (b * a) ey]
  refine (localMap_scale _ i a b ex).trans (localMap_congr _ _ i _ _ _ _ ?_)
  funext j
  simp [pull_comp, h, b]

noncomputable abbrev A (I : Type u) (S : Scheme.{u}) := AffineSpace I S

noncomputable def W (I : Type u) (S : Scheme.{u}) : (A I S).Opens :=
  ⨆ i : I, (A I S).basicOpen (AffineSpace.coord S i)

noncomputable def vW {S : Scheme.{u}} (i : I) : Γ (W I S).toScheme :=
  pull (W I S).ι (AffineSpace.coord S i)

lemma coverW {S : Scheme.{u}} (t : (W I S).toScheme) :
    ∃ i : I, t ∈ (W I S).toScheme.basicOpen (vW i) := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp t.2
  refine ⟨i, ?_⟩
  have hh := Scheme.Hom.preimage_basicOpen_top (W I S).ι (AffineSpace.coord S i)
  change pre (W I S).ι ((A I S).basicOpen (AffineSpace.coord S i)) =
    (W I S).toScheme.basicOpen (vW i) at hh
  rw [← hh]
  exact hi

noncomputable def q₀ [Fintype I] (S : Scheme.{u}) : (W I S).toScheme ⟶ P I :=
  pmap vW coverW

lemma memW {S T : Scheme.{u}} (x : T ⟶ A I S) (t : T) :
    x t ∈ W I S ↔ ∃ i : I, t ∈ T.basicOpen (pull x (AffineSpace.coord S i)) := by
  rw [W, Opens.mem_iSup]
  apply exists_congr
  intro i
  have hh := Scheme.Hom.preimage_basicOpen_top x (AffineSpace.coord S i)
  change pre x ((A I S).basicOpen (AffineSpace.coord S i)) =
    T.basicOpen (pull x (AffineSpace.coord S i)) at hh
  exact Iff.of_eq (congrArg (fun U : T.Opens => t ∈ U) hh)

lemma scale_coord {S T : Scheme.{u}} (x : T ⟶ A I S) (a : (Γ T)ˣ) (i : I) :
    pull (scale x a) (AffineSpace.coord S i) =
      (a : Γ T) * pull x (AffineSpace.coord S i) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

lemma scale_over {S T : Scheme.{u}} (x : T ⟶ A I S) (a : (Γ T)ˣ) :
    scale x a ≫ (A I S ↘ S) = x ≫ (A I S ↘ S) :=
  AffineSpace.homOfVector_over _ _

lemma scale_lift {S T : Scheme.{u}} (x : T ⟶ (W I S).toScheme) (a : (Γ T)ˣ) :
    ∃ y : T ⟶ (W I S).toScheme, y ≫ (W I S).ι = scale (x ≫ (W I S).ι) a := by
  let f := scale (x ≫ (W I S).ι) a
  have hf : Set.range f ⊆ Set.range (W I S).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply (memW f t).mpr
    obtain ⟨i, hi⟩ := (memW (x ≫ (W I S).ι) t).mp (x t).2
    refine ⟨i, ?_⟩
    change t ∈ T.basicOpen (pull (scale _ a) (AffineSpace.coord S i))
    rw [scale_coord, T.basicOpen_mul, T.basicOpen_of_isUnit a.isUnit, top_inf_eq]
    exact hi
  exact ⟨IsOpenImmersion.lift (W I S).ι f hf, IsOpenImmersion.lift_fac _ _ _⟩

lemma lift_chart [Fintype I] {S T : Scheme.{u}} (g : T ⟶ S) (i : I)
    (f : T ⟶ Spec (.of (Away (G I) (MvPolynomial.X i)))) :
    ∃ x : T ⟶ (W I S).toScheme, x ≫ q₀ S = f ≫ incl i ∧
      x ≫ (W I S).ι ≫ (A I S ↘ S) = g := by
  let w : I → Γ T := fun j => toRing f (ratio i j)
  let z := AffineSpace.homOfVector g w
  have hz (j : I) : pull z (AffineSpace.coord S j) = w j :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hw : w i = 1 := by simp [w, ratio_self]
  have hr : Set.range z ⊆ Set.range (W I S).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply (memW z t).mpr
    refine ⟨i, ?_⟩
    rw [hz, hw, T.basicOpen_one]
    trivial
  let x := IsOpenImmersion.lift (W I S).ι z hr
  have hxz : x ≫ (W I S).ι = z := IsOpenImmersion.lift_fac _ _ _
  have hv (j : I) : pull x (vW j) = w j := by
    rw [← hz j, ← hxz, pull_comp]
    rfl
  have hu : pull x (vW i) = ↑(1 : (Γ T)ˣ) := (hv i).trans hw
  refine ⟨x, ?_, ?_⟩
  · rw [q₀, pmap_on vW coverW x i 1 hu, localMap, ← fromRing_toRing f]
    have hc : ce (fun j => pull x (vW j)) i 1 hu = toRing f := by
      apply chart_ext i
      intro j
      rw [ce_ratio, hv]
      simp [w]
    rw [hc]
  · rw [← Category.assoc, hxz]
    exact AffineSpace.homOfVector_over _ _

end ProjectiveQuotient

open ProjectiveQuotient

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_373039.main := by
  classical
  intro S n
  let I := ULift (Fin (n + 1))
  letI : Fintype I := inferInstanceAs (Fintype (ULift (Fin (n + 1))))
  change ∃ (V : (A I S).Opens) (q : V.toScheme ⟶ Limits.prod (P I) S),
    q ≫ prod.snd = V.ι ≫ (A I S ↘ S) ∧
    (∀ (T : Scheme) (x : T ⟶ V.toScheme) (a : (Γ T)ˣ),
      ∃ y : T ⟶ V.toScheme, y ≫ V.ι = scale (x ≫ V.ι) a) ∧
    (∀ (T : Scheme) (f : T ⟶ Limits.prod (P I) S) (t : T),
      ∃ U : T.Opens, t ∈ U ∧ ∃ x : U.toScheme ⟶ V.toScheme, x ≫ q = U.ι ≫ f) ∧
    (∀ (T : Scheme) (x y : T ⟶ V.toScheme), x ≫ q = y ≫ q ↔
      ∀ t : T, ∃ U : T.Opens, t ∈ U ∧ ∃ a : (Γ U.toScheme)ˣ,
        U.ι ≫ y ≫ V.ι = scale (U.ι ≫ x ≫ V.ι) a)
  let q : (W I S).toScheme ⟶ Limits.prod (P I) S :=
    Limits.prod.lift (q₀ S) ((W I S).ι ≫ (A I S ↘ S))
  have qf : q ≫ prod.fst = q₀ S := prod.lift_fst _ _
  have qs : q ≫ prod.snd = (W I S).ι ≫ (A I S ↘ S) := prod.lift_snd _ _
  refine ⟨W I S, q, qs, ?_, ?_, ?_⟩
  · exact fun _ x a => scale_lift x a
  · intro T f t
    let f₀ : T ⟶ P I := f ≫ prod.fst
    obtain ⟨i, hi⟩ := proj_cover (f₀ t)
    let U := pre f₀ (incl i).opensRange
    have hh : Set.range (U.ι ≫ f₀) ⊆ Set.range (incl i) := by
      rintro _ ⟨z, rfl⟩
      exact z.2
    let k := IsOpenImmersion.lift (incl i) (U.ι ≫ f₀) hh
    obtain ⟨x, hx, hg⟩ := lift_chart (U.ι ≫ f ≫ prod.snd) i k
    refine ⟨U, hi, x, ?_⟩
    apply prod.hom_ext
    · simpa only [Category.assoc, qf, f₀] using
        (show x ≫ q₀ S = U.ι ≫ f₀ from hx.trans (IsOpenImmersion.lift_fac _ _ _))
    · simpa only [Category.assoc, qs] using hg
  · intro T x y
    constructor
    · intro h t
      have hp : x ≫ q₀ S = y ≫ q₀ S := by
        simpa only [Category.assoc, qf] using congrArg (fun f => f ≫ prod.fst) h
      have hs : x ≫ (W I S).ι ≫ (A I S ↘ S) =
          y ≫ (W I S).ι ≫ (A I S ↘ S) := by
        simpa only [Category.assoc, qs] using congrArg (fun f => f ≫ prod.snd) h
      obtain ⟨i, hi⟩ := coverW (x t)
      have hy : y t ∈ (W I S).toScheme.basicOpen (vW i) := by
        apply (pmap_mem _ coverW i (y t)).mp
        have hpt := congrArg (fun (f : T ⟶ P I) => f t) hp
        change pmap vW coverW (x t) = pmap vW coverW (y t) at hpt
        rw [← hpt]
        exact (pmap_mem _ coverW i (x t)).mpr hi
      let U := T.basicOpen (pull x (vW i)) ⊓ T.basicOpen (pull y (vW i))
      have ex := Scheme.Hom.preimage_basicOpen_top x (vW i)
      have ey := Scheme.Hom.preimage_basicOpen_top y (vW i)
      change pre x ((W I S).toScheme.basicOpen (vW i)) = _ at ex
      change pre y ((W I S).toScheme.basicOpen (vW i)) = _ at ey
      have ht : t ∈ U := ⟨ex ▸ hi, ey ▸ hy⟩
      let X := U.ι ≫ x
      let Y := U.ι ≫ y
      obtain ⟨a, ha⟩ := pull_unit X (vW i) (fun z => by
        change U.ι z ∈ pre x ((W I S).toScheme.basicOpen (vW i))
        rw [ex]
        exact z.2.1)
      obtain ⟨b, hb⟩ := pull_unit Y (vW i) (fun z => by
        change U.ι z ∈ pre y ((W I S).toScheme.basicOpen (vW i))
        rw [ey]
        exact z.2.2)
      have he : X ≫ pmap vW coverW = Y ≫ pmap vW coverW := by
        simpa only [X, Y, Category.assoc, q₀] using congrArg (fun f => U.ι ≫ f) hp
      rw [pmap_on vW coverW X i a ha.symm, pmap_on vW coverW Y i b hb.symm] at he
      refine ⟨U, ht, b * a⁻¹, AffineSpace.hom_ext ?_ ?_⟩
      · rw [scale_over]
        simpa only [Category.assoc] using congrArg (fun f => U.ι ≫ f) hs.symm
      · intro j
        have hj := localMap_ratios _ _ _ _ _ _ _ he j
        change pull (Y ≫ (W I S).ι) (AffineSpace.coord S j) =
          pull (scale (X ≫ (W I S).ι) (b * a⁻¹)) (AffineSpace.coord S j)
        rw [scale_coord, pull_comp, pull_comp, Units.val_mul]
        change pull Y (vW j) = (b : Γ U.toScheme) * ↑a⁻¹ * pull X (vW j)
        calc
          pull Y (vW j) = (pull Y (vW j) * (↑b⁻¹ : Γ U.toScheme)) * ↑b := by simp
          _ = _ := by rw [← hj]; ring
    · intro h
      apply Scheme.hom_ext_of_forall
      intro t
      obtain ⟨U, ht, a, ha⟩ := h t
      let X := U.ι ≫ x
      let Y := U.ι ≫ y
      have e : Y ≫ (W I S).ι = scale (X ≫ (W I S).ι) a := by
        simpa only [X, Y, Category.assoc] using ha
      refine ⟨U, ht, ?_⟩
      apply prod.hom_ext
      · have hv (j : I) : pull Y (vW j) = (a : Γ U.toScheme) * pull X (vW j) := by
          simpa only [scale_coord, pull_comp, vW] using
            congrArg (fun f => pull f (AffineSpace.coord S j)) e
        simpa only [X, Y, Category.assoc, qf, q₀] using
          pmap_scale vW coverW X Y a hv
      · have hh := congrArg (fun f => f ≫ (A I S ↘ S)) e
        simpa only [X, Y, Category.assoc, qs, scale_over] using hh.symm
