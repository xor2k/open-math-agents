import OMAStatements.S_mo_407069
import Mathlib

open CategoryTheory OMA.S_mo_407069

universe w₁' w₂' w₃' u'

namespace Aux407069

variable {R : Type u'} [CommRing R]

theorem res_zero {f : R} {M N : ModuleCat.{u'} R} {φ : M ⟶ N} (h : (res f).map φ = 0) (m : M) :
    ∃ n : ℕ, f ^ n • φ.hom m = 0 := by
  have h1 := congrArg (fun ψ => ψ.hom (M.localizedModuleMkLinearMap (Submonoid.powers f) m)) h
  have h2 : (N.localizedModuleMkLinearMap (Submonoid.powers f)) (φ.hom m) = 0 := by
    have h3 := IsLocalizedModule.map_apply (Submonoid.powers f) (M.localizedModuleMkLinearMap (Submonoid.powers f))
      (N.localizedModuleMkLinearMap (Submonoid.powers f)) φ.hom m
    rw [← h3]
    exact h1
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers f) _).1 h2
  exact ⟨n, hn⟩

theorem mod_glue {f g : R} (hc : IsCoprime f g) {M N : ModuleCat.{u'} R} {φ : M ⟶ N} (hf : (res f).map φ = 0)
    (hg : (res g).map φ = 0) : φ = 0 := by
  ext m
  obtain ⟨n, hn⟩ := res_zero hf m
  obtain ⟨k, hk⟩ := res_zero hg m
  obtain ⟨a, b, hab⟩ := hc.pow (m := n) (n := k)
  change φ.hom m = 0
  rw [← one_smul R (φ.hom m), ← hab, add_smul, mul_smul, mul_smul, hn, hk, smul_zero, smul_zero, add_zero]

/-- the localization at f, inside the fraction field -/
def loc (f : R) (K : Type u') [Field K] [Algebra R K] : Submodule R K where
  carrier := {x | ∃ (n : ℕ) (r : R), f ^ n • x = algebraMap R K r}
  add_mem' := by
    rintro x y ⟨n, r, h⟩ ⟨m, s, h'⟩
    refine ⟨n + m, f ^ m * r + f ^ n * s, ?_⟩
    rw [smul_add, map_add, map_mul, map_mul, ← h, ← h', ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, smul_smul,
      pow_add, mul_comm (f ^ m)]
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c x ⟨n, r, h⟩
    refine ⟨n, c * r, ?_⟩
    rw [smul_comm, h, map_mul, Algebra.smul_def]

variable (K : Type u') [Field K] [Algebra R K]

theorem mem_loc (f r : R) : algebraMap R K r ∈ loc f K := ⟨0, r, by simp⟩

def incl (f : R) : R →ₗ[R] loc f K where
  toFun r := ⟨algebraMap R K r, mem_loc K f r⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c r := Subtype.ext (by simp [Algebra.smul_def])

def dg (f g : R) : (loc f K × loc g K) →ₗ[R] K :=
  (loc f K).subtype.comp (LinearMap.fst _ _ _) - (loc g K).subtype.comp (LinearMap.snd _ _ _)

def ses (f g : R) : ShortComplex (ModuleCat.{u'} R) where
  X₁ := ModuleCat.of R R
  X₂ := ModuleCat.of R (loc f K × loc g K)
  X₃ := ModuleCat.of R (LinearMap.range (dg K f g))
  f := ModuleCat.ofHom ((incl K f).prod (incl K g))
  g := ModuleCat.ofHom (dg K f g).rangeRestrict
  zero := by
    refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    exact Subtype.ext (sub_self _)

variable [IsDomain R] [IsFractionRing R K]

theorem inter {f g : R} (hc : IsCoprime f g) {x : K} (hf : x ∈ loc f K) (hg : x ∈ loc g K) : ∃ r, algebraMap R K r = x := by
  obtain ⟨n, r, h⟩ := hf
  obtain ⟨k, s, h'⟩ := hg
  obtain ⟨a, b, hab⟩ := hc.pow (m := n) (n := k)
  refine ⟨a * r + b * s, ?_⟩
  rw [map_add, map_mul, map_mul, ← h, ← h', ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, smul_smul, ← add_smul, hab,
    one_smul]

theorem ses_exact {f g : R} (hc : IsCoprime f g) : (ses K f g).ShortExact where
  exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    constructor
    · intro h
      have h1 : x - y = 0 := congrArg Subtype.val h
      have h2 : x = y := sub_eq_zero.1 h1
      subst h2
      obtain ⟨r, rfl⟩ := inter K hc hx hy
      exact ⟨r, rfl⟩
    · rintro ⟨r, hr⟩
      rw [← hr]
      exact Subtype.ext (sub_self _)
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    intro a b h
    have h1 := congrArg (fun z : loc f K × loc g K => (z.1 : K)) h
    exact IsFractionRing.injective R K h1
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    exact (dg K f g).surjective_rangeRestrict

theorem res_incl_iso (f : R) : IsIso ((res f).map (ModuleCat.ofHom (incl K f))) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  let S := Submonoid.powers f
  let a := (ModuleCat.of R R).localizedModuleMkLinearMap S
  let b := (ModuleCat.of R (loc f K)).localizedModuleMkLinearMap S
  haveI ha : IsLocalizedModule S a := ModuleCat.localizedModule_isLocalizedModule _ _
  haveI hb : IsLocalizedModule S b := ModuleCat.localizedModule_isLocalizedModule _ _
  change Function.Bijective (IsLocalizedModule.map S a b (incl K f))
  constructor
  · apply IsLocalizedModule.map_injective
    intro x y h
    exact IsFractionRing.injective R K (congrArg Subtype.val h)
  · intro y
    obtain ⟨⟨⟨x, n, r, hx⟩, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S b y
    refine ⟨IsLocalizedModule.mk' a r (⟨f ^ n, n, rfl⟩ * s), ?_⟩
    rw [IsLocalizedModule.map_mk']
    have h1 : incl K f r = (⟨f ^ n, n, rfl⟩ : S) • (⟨x, n, r, hx⟩ : loc f K) := Subtype.ext hx.symm
    rw [h1]
    exact IsLocalizedModule.mk'_cancel_left (f := b) (⟨x, n, r, hx⟩ : loc f K) (⟨f ^ n, n, rfl⟩ : S) s

/-- if the first map of a short exact sequence becomes split after an exact functor, its class becomes zero -/
theorem kill {S : ShortComplex (ModuleCat.{u'} R)} (hS : S.ShortExact) {f : R} [HasDerivedCategory.{w₁'} (ModuleCat.{u'} R)]
    [HasDerivedCategory.{w₂'} (ModuleCat.{u'} (Localization (Submonoid.powers f)))]
    (h : IsSplitMono ((res f).map S.f)) : (res f).mapDerivedCategory.map hS.singleδ = 0 := by
  let F := (res f).mapDerivedCategory
  let G₁ := DerivedCategory.singleFunctor (ModuleCat.{u'} R) 0
  let G₂ := DerivedCategory.singleFunctor (ModuleCat.{u'} (Localization (Submonoid.powers f))) 0
  let e := (res f).mapDerivedCategorySingleFunctor 0
  have h1 : IsSplitMono (F.map (G₁.map S.f)) := by
    have h2 : F.map (G₁.map S.f) = e.hom.app S.X₁ ≫ G₂.map ((res f).map S.f) ≫ e.inv.app S.X₂ := by
      have := e.hom.naturality S.f
      rw [← Category.assoc]
      erw [← this]
      simp [F, G₁]
    rw [h2]
    infer_instance
  have h3 : hS.singleδ ≫ (G₁.map S.f)⟦(1 : ℤ)⟧' = 0 :=
    Pretriangulated.comp_distTriang_mor_zero₃₁ _ hS.singleTriangle_distinguished
  have h4 := congrArg F.map h3
  rw [F.map_comp, F.map_zero] at h4
  have h5 := (F.commShiftIso (1 : ℤ)).hom.naturality (G₁.map S.f)
  have h6 : F.map hS.singleδ ≫ (F.commShiftIso (1 : ℤ)).hom.app (G₁.obj S.X₁) ≫ (F.map (G₁.map S.f))⟦(1 : ℤ)⟧' = 0 := by
    have h7 : (F.commShiftIso (1 : ℤ)).hom.app (G₁.obj S.X₁) ≫ (F.map (G₁.map S.f))⟦(1 : ℤ)⟧' =
        F.map ((G₁.map S.f)⟦(1 : ℤ)⟧') ≫ (F.commShiftIso (1 : ℤ)).hom.app (G₁.obj S.X₂) := h5.symm
    rw [h7, ← Category.assoc, h4, Limits.zero_comp]
  have : IsSplitMono ((F.map (G₁.map S.f))⟦(1 : ℤ)⟧') := inferInstance
  rw [← Category.assoc] at h6
  have h8 := (cancel_mono ((F.map (G₁.map S.f))⟦(1 : ℤ)⟧')).1 (h6.trans Limits.zero_comp.symm)
  exact (cancel_mono ((F.commShiftIso (1 : ℤ)).hom.app (G₁.obj S.X₁))).1 (h8.trans Limits.zero_comp.symm)

theorem split_of_zero {S : ShortComplex (ModuleCat.{u'} R)} (hS : S.ShortExact) [HasDerivedCategory.{w₁'} (ModuleCat.{u'} R)]
    (h : hS.singleδ = 0) : ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 _ := by
  let G := DerivedCategory.singleFunctor (ModuleCat.{u'} R) 0
  obtain ⟨t, ht⟩ := Pretriangulated.Triangle.coyoneda_exact₃ _ hS.singleTriangle_distinguished (𝟙 (G.obj S.X₃))
    ((Category.id_comp _).trans h)
  refine ⟨G.preimage t, G.map_injective ?_⟩
  have h1 : G.map (G.preimage (X := S.X₃) (Y := S.X₂) t) = t := G.map_preimage (X := S.X₃) (Y := S.X₂) t
  rw [G.map_comp, G.map_id]
  exact (congrArg (fun z => z ≫ G.map S.g) h1).trans ht.symm

theorem div_zero [IsNoetherianRing R] {f : R} (h0 : f ≠ 0) (hf : ¬ IsUnit f) (T : loc f K →ₗ[R] R) : T = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, ha⟩ := x
  have hf0 : ∀ n : ℕ, T ⟨a, ha⟩ ∈ Ideal.span {f} ^ n := by
    intro n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    obtain ⟨m, r, h⟩ := ha
    have hfK : algebraMap R K (f ^ n) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (by simpa using h0)
    have hb0 : f ^ n • ((algebraMap R K (f ^ n))⁻¹ * a) = a := by
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hfK, one_mul]
    have hb : (algebraMap R K (f ^ n))⁻¹ * a ∈ loc f K := ⟨m + n, r, by rw [pow_add, mul_smul, hb0, h]⟩
    refine ⟨T ⟨_, hb⟩, ?_⟩
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    exact Subtype.ext hb0.symm
  have h1 := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {f}) (by rwa [Ne, Ideal.span_singleton_eq_top])
  have h2 : T ⟨a, ha⟩ ∈ ⨅ i : ℕ, Ideal.span {f} ^ i := by
    rw [Ideal.mem_iInf]
    exact hf0
  rw [h1] at h2
  exact h2

theorem no_retraction [IsNoetherianRing R] {f g : R} (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hf : ¬ IsUnit f) (hg : ¬ IsUnit g)
    (T : (loc f K × loc g K) →ₗ[R] R) : T = 0 := by
  apply LinearMap.prod_ext
  · rw [div_zero K hf0 hf (T.comp (LinearMap.inl _ _ _)), LinearMap.zero_comp]
  · rw [div_zero K hg0 hg (T.comp (LinearMap.inr _ _ _)), LinearMap.zero_comp]

theorem split_fst (f g : R) : IsSplitMono ((res f).map (ses K f g).f) := by
  have := res_incl_iso K f
  have h : (ses K f g).f ≫ ModuleCat.ofHom (LinearMap.fst R (loc f K) (loc g K)) = ModuleCat.ofHom (incl K f) := rfl
  let e := asIso ((res f).map (ModuleCat.ofHom (incl K f)))
  refine IsSplitMono.mk' ⟨(res f).map (ModuleCat.ofHom (LinearMap.fst R (loc f K) (loc g K))) ≫ e.inv, ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ e.inv)
    (((res f).map_comp _ _).symm.trans (congrArg (fun z => (res f).map z) h))).trans e.hom_inv_id)

theorem split_snd (f g : R) : IsSplitMono ((res g).map (ses K f g).f) := by
  have := res_incl_iso K g
  have h : (ses K f g).f ≫ ModuleCat.ofHom (LinearMap.snd R (loc f K) (loc g K)) = ModuleCat.ofHom (incl K g) := rfl
  let e := asIso ((res g).map (ModuleCat.ofHom (incl K g)))
  refine IsSplitMono.mk' ⟨(res g).map (ModuleCat.ofHom (LinearMap.snd R (loc f K) (loc g K))) ≫ e.inv, ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ e.inv)
    (((res g).map_comp _ _).symm.trans (congrArg (fun z => (res g).map z) h))).trans e.hom_inv_id)

end Aux407069

open Aux407069 in
theorem OMA.solution : type_of% @OMA.S_mo_407069.main := by
  intro R _ _ _ f g hc
  refine ⟨fun M N φ => mod_glue hc, ?_⟩
  intro hf hg _ _ _
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hg (isCoprime_zero_left.1 hc)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf (isCoprime_zero_right.1 hc)
  have hS := ses_exact (FractionRing R) hc
  refine ⟨_, _, hS.singleδ, ?_, kill hS (split_fst _ f g), kill hS (split_snd _ f g)⟩
  intro h
  obtain ⟨s, hs⟩ := split_of_zero hS h
  haveI := hS.mono_f
  let σ := ShortComplex.Splitting.ofExactOfSection _ hS.exact s hs hS.mono_f
  have h1 : σ.r.hom = 0 := no_retraction (FractionRing R) hf0 hg0 hf hg σ.r.hom
  let o : (ses (FractionRing R) f g).X₁ := (1 : R)
  have h2 := congrArg (fun φ : (ses (FractionRing R) f g).X₁ ⟶ (ses (FractionRing R) f g).X₁ => φ.hom o) σ.f_r
  have h3 : σ.r.hom ((ses (FractionRing R) f g).f.hom o) = o := h2
  rw [h1] at h3
  exact zero_ne_one (α := R) h3
