import OMAStatements.S_mo_279930
open OMA.S_mo_279930
open MeasureTheory Set Function

namespace Proof279930

lemma supp_closed {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (h : IsLocallyConstant f) : IsClosed (support f) :=
  (h.isOpen_fiber 0).isClosed_compl

lemma supp_compact {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (h : IsTest f) : IsCompact (support f) := by
  simpa only [HasCompactSupport, tsupport, (supp_closed h.1).closure_eq] using h.2

def tests (X : Type*) [TopologicalSpace X] : Submodule ℂ (X → ℂ) where
  carrier := {f | IsTest f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c f hf := ⟨(IsLocallyConstant.const c).mul hf.1, hf.2.smul_left⟩

lemma test_extend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {e : X → Y} (he : Topology.IsOpenEmbedding e) {f : X → ℂ} (hf : IsTest f) :
    IsTest (Function.extend e f 0) := by
  classical
  have hc : IsCompact (e '' support f) := (supp_compact hf).image he.continuous
  have hzero : ∀ y ∉ e '' support f, Function.extend e f 0 y = 0 := by
    intro y hy
    by_cases h : y ∈ range e
    · obtain ⟨x, rfl⟩ := h
      rw [he.injective.extend_apply]
      exact not_not.mp (fun hn => hy ⟨x, hn, rfl⟩)
    · exact Function.extend_apply' _ _ _ (by simpa using h)
  refine ⟨(IsLocallyConstant.iff_exists_open _).mpr ?_, HasCompactSupport.intro hc hzero⟩
  intro y
  by_cases hy : y ∈ e '' support f
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨U, hU, hxU, hconst⟩ := (IsLocallyConstant.iff_exists_open _).mp hf.1 x
    refine ⟨e '' U, he.isOpenMap _ hU, ⟨x, hxU, rfl⟩, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    simpa only [he.injective.extend_apply] using hconst x' hx'
  · exact ⟨_, hc.isClosed.isOpen_compl, hy, fun z hz => (hzero z hz).trans (hzero y hy).symm⟩

variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]

lemma units_open : Topology.IsOpenEmbedding (Units.val : Fˣ → F) := by
  exact Units.isOpenEmbedding_val

lemma punct_open : Topology.IsOpenEmbedding (Subtype.val : Punctured F → F × F × F) := by
  apply IsOpen.isOpenEmbedding_subtypeVal
  exact isClosed_singleton.isOpen_compl

lemma orb_int [SecondCountableTopology F] [MeasurableSpace Fˣ] [BorelSpace Fˣ] (ν : Measure Fˣ)
    [Measure.IsHaarMeasure ν] {f : Punctured F → ℂ} (hf : IsTest f) (t : Fˣ) :
    Integrable (orbitalDifference f t) (ν.prod ν) := by
  classical
  letI : SecondCountableTopology Fˣ := (units_open (F := F)).isEmbedding.secondCountableTopology
  let g : F × F × F → ℂ := Function.extend Subtype.val f 0
  have hg : IsTest g := test_extend punct_open hf
  let A : F × F → F × F × F := fun p => (p.1, p.2, (t : F) * p.1 * p.2)
  let B : F × F → F × F × F := fun p => (p.1, p.2, 0)
  have hA : Continuous A := by fun_prop
  have hB : Continuous B := by fun_prop
  let d : F × F → ℂ := fun p => g (A p) - g (B p)
  have hd : IsLocallyConstant d := by
    exact (hg.1.comp_continuous hA).add (hg.1.comp_continuous hB).neg
  let e : Fˣ × Fˣ → F × F := Prod.map Units.val Units.val
  have he : Topology.IsOpenEmbedding e := units_open.prodMap units_open
  have hr : support d ⊆ range e := by
    intro p hp
    have hne : d p ≠ 0 := hp
    have hx : p.1 ≠ 0 := fun h => hne (by simp [d, A, B, h])
    have hy : p.2 ≠ 0 := fun h => hne (by simp [d, A, B, h])
    exact ⟨(Units.mk0 _ hx, Units.mk0 _ hy), rfl⟩
  let K := (fun p : F × F × F => (p.1, p.2.1)) '' support g
  have hK : IsCompact K := (supp_compact hg).image (continuous_fst.prodMk continuous_snd.fst)
  have hsub : support d ⊆ K := by
    intro p hp
    by_cases h : g (A p) = 0
    · exact ⟨B p, by
        intro hz
        exact hp (by simp [d, h, show g (B p) = 0 from hz]), rfl⟩
    · exact ⟨A p, h, rfl⟩
  have hc : IsCompact (support d) := hK.of_isClosed_subset (supp_closed hd) hsub
  have hcs : HasCompactSupport (d ∘ e) :=
    HasCompactSupport.of_support_subset_isCompact
      (by
        apply (he.isInducing.isCompact_iff).mpr
        change IsCompact (e '' (e ⁻¹' support d))
        rwa [image_preimage_eq_of_subset hr]) (fun _ h => h)
  have eq : orbitalDifference f t = d ∘ e := by
    funext p
    have hh := (punct_open (F := F)).injective
    simp only [orbitalDifference, d, A, B, e, comp_apply, Prod.map, g]
    exact congrArg₂ (· - ·)
      (hh.extend_apply f 0 (point p.1 p.2 _)).symm
      (hh.extend_apply f 0 (point p.1 p.2 0)).symm
  rw [eq]
  exact (hd.continuous.comp he.continuous).integrable_of_hasCompactSupport hcs

lemma compact_open {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V, IsCompact V ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let p : K := ⟨x, interior_subset hxK⟩
  obtain ⟨V, hV, hp, hsub⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
    (show p ∈ Subtype.val ⁻¹' interior K from hxK)
    (isOpen_interior.preimage continuous_subtype_val)
  have hc : IsClopen V := hV
  let W := (Subtype.val : K → X) '' V
  have hw : W = (Subtype.val : interior K → X) ''
      ((fun q : interior K => (⟨q.val, interior_subset q.property⟩ : K)) ⁻¹' V) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q.val, hsub hq⟩, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q.val, interior_subset q.property⟩, hq, rfl⟩
  refine ⟨W, hc.isClosed.isCompact.image continuous_subtype_val, ?_, ⟨p, hp, rfl⟩, ?_⟩
  · rw [hw]
    exact isOpen_interior.isOpenEmbedding_subtypeVal.isOpenMap _
      (hc.isOpen.preimage (continuous_subtype_val.subtype_mk _))
  · rintro _ ⟨q, _, rfl⟩
    exact hKU q.property

noncomputable def bump {X : Type*} (U : Set X) : X → ℂ :=
  U.indicator (fun _ => 1)

lemma bump_test {X : Type*} [TopologicalSpace X] [T2Space X] {U : Set X}
    (hc : IsCompact U) (ho : IsOpen U) : IsTest (bump U) := by
  classical
  refine ⟨(IsLocallyConstant.iff_exists_open _).mpr ?_, HasCompactSupport.intro hc ?_⟩
  · intro x
    by_cases h : x ∈ U
    · exact ⟨U, ho, h, fun y hy => by simp [bump, h, hy]⟩
    · exact ⟨Uᶜ, hc.isClosed.isOpen_compl, h, fun y hy => by
        have hn : y ∉ U := hy
        simp [bump, h, hn]⟩
  · intro x hx
    simp [bump, hx]

lemma bump_integral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) {U : Set X} (ho : IsOpen U) :
    ∫ x, bump U x ∂μ = (μ.real U : ℂ) := by
  rw [bump, integral_indicator ho.measurableSet, integral_const, measureReal_restrict_apply_univ]
  simp [Complex.real_smul]

def coords : (Fˣ × Fˣ) × Fˣ ≃ₜ OpenTorus F where
  toFun p := (p.1.1, p.1.2, p.2 * (p.1.1 * p.1.2))
  invFun u := ((u.1, u.2.1), parameter u)
  left_inv p := by simp [parameter]
  right_inv u := by simp [parameter]
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold parameter; fun_prop

lemma coords_act (g : Fˣ × Fˣ) (p : (Fˣ × Fˣ) × Fˣ) :
    coords (g * p.1, p.2) = actOpen g.1 g.2 (coords p) := by
  unfold coords actOpen
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · rfl
  change p.2 * ((g.1 * p.1.1) * (g.2 * p.1.2)) = g.1 * g.2 * (p.2 * (p.1.1 * p.1.2))
  ac_rfl

def incl : OpenTorus F → Punctured F := fun u => point u.1 u.2.1 u.2.2

lemma incl_open : Topology.IsOpenEmbedding (incl (F := F)) := by
  have h : Topology.IsOpenEmbedding (fun u : OpenTorus F =>
      ((u.1 : F), (u.2.1 : F), (u.2.2 : F))) :=
    units_open.prodMap (units_open.prodMap units_open)
  exact Topology.IsOpenEmbedding.of_comp incl punct_open h

lemma ez_eq {f : OpenTorus F → ℂ} :
    extendByZero f = Function.extend incl f 0 := by
  classical
  funext u
  by_cases h : u ∈ range (incl (F := F))
  · obtain ⟨v, rfl⟩ := h
    rw [incl_open.injective.extend_apply]
    simp [extendByZero, incl, point, Units.ne_zero]
  · rw [Function.extend_apply' _ _ _ (by simpa using h)]
    unfold extendByZero
    split_ifs with h₁ h₂ h₃
    · exact (h ⟨(Units.mk0 _ h₁, Units.mk0 _ h₂, Units.mk0 _ h₃), Subtype.ext (by
        exact Prod.ext rfl (Prod.ext rfl rfl))⟩).elim
    all_goals rfl

lemma ez_orb (f : OpenTorus F → ℂ) (t : Fˣ) (p : Fˣ × Fˣ) :
    orbitalDifference (extendByZero f) t p = f (coords (p, t)) := by
  unfold orbitalDifference
  have e : point p.1 p.2 ((t : F) * (p.1 : F) * (p.2 : F)) = incl (coords (p,t)) := by
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · rfl
    change (t : F) * ↑p.1 * ↑p.2 = (t : F) * (↑p.1 * ↑p.2)
    exact mul_assoc _ _ _
  rw [e, ez_eq, incl_open.injective.extend_apply, ← ez_eq]
  simp [extendByZero, point]

def pAct (a b : Fˣ) : Punctured F ≃ₜ Punctured F where
  toFun := actPunctured a b
  invFun := actPunctured a⁻¹ b⁻¹
  left_inv u := by
    apply Subtype.ext
    apply Prod.ext _ (Prod.ext _ _)
    · change (↑a⁻¹ : F) * ((a : F) * u.val.1) = _
      simp [← mul_assoc, ← Units.val_mul]
    · change (↑b⁻¹ : F) * ((b : F) * u.val.2.1) = _
      simp [← mul_assoc, ← Units.val_mul]
    · change (↑a⁻¹ : F) * ↑b⁻¹ * ((a : F) * ↑b * u.val.2.2) = _
      calc
        _ = ((↑a⁻¹ : F) * ↑a) * ((↑b⁻¹ : F) * ↑b) * u.val.2.2 := by ac_rfl
        _ = _ := by simp [← Units.val_mul]
  right_inv u := by
    apply Subtype.ext
    apply Prod.ext _ (Prod.ext _ _)
    · change (a : F) * ((↑a⁻¹ : F) * u.val.1) = _
      simp [← mul_assoc, ← Units.val_mul]
    · change (b : F) * ((↑b⁻¹ : F) * u.val.2.1) = _
      simp [← mul_assoc, ← Units.val_mul]
    · change (a : F) * ↑b * ((↑a⁻¹ : F) * ↑b⁻¹ * u.val.2.2) = _
      calc
        _ = ((a : F) * ↑a⁻¹) * ((b : F) * ↑b⁻¹) * u.val.2.2 := by ac_rfl
        _ = _ := by simp [← Units.val_mul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun u : Punctured F => ((a : F) * u.val.1, (b : F) * u.val.2.1,
      (a : F) * (b : F) * u.val.2.2))
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    change Continuous (fun u : Punctured F => ((↑a⁻¹ : F) * u.val.1, (↑b⁻¹ : F) * u.val.2.1,
      (↑a⁻¹ : F) * (↑b⁻¹ : F) * u.val.2.2))
    fun_prop

lemma orb_act (a b : Fˣ) (f : Punctured F → ℂ) (t : Fˣ) (p : Fˣ × Fˣ) :
    orbitalDifference (fun u => f (actPunctured a b u)) t p =
      orbitalDifference f t ((a,b) * p) := by
  unfold orbitalDifference
  congr 1 <;> apply congrArg f <;> apply Subtype.ext <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> try rfl
  · change (a : F) * (b : F) * ((t : F) * ↑p.1 * ↑p.2) =
      (t : F) * ((a : F) * ↑p.1) * ((b : F) * ↑p.2)
    ac_rfl
  · exact mul_zero _

section
variable [SecondCountableTopology F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
variable (ν : Measure Fˣ) [Measure.IsHaarMeasure ν]

noncomputable def orbMap : tests (Punctured F) →ₗ[ℂ] (Fˣ → ℂ) where
  toFun f := regularizedOrbitalIntegral ν f
  map_add' f g := by
    funext t
    change (∫ p, orbitalDifference (f.val + g.val) t p ∂ν.prod ν) = _
    have eq : orbitalDifference (f.val + g.val) t =
        orbitalDifference f.val t + orbitalDifference g.val t := by
      funext p
      simp only [orbitalDifference, Pi.add_apply]
      ring
    rw [eq]
    exact integral_add (orb_int ν f.property t) (orb_int ν g.property t)
  map_smul' c f := by
    funext t
    change (∫ p, orbitalDifference (c • f.val) t p ∂ν.prod ν) = _
    have eq : orbitalDifference (c • f.val) t = c • orbitalDifference f.val t := by
      funext p
      simp [orbitalDifference, mul_sub]
    rw [eq]
    exact integral_smul c _

lemma build (L : Functional Fˣ) : ∃ T : Functional (Punctured F),
    InvariantOnPunctured T ∧ ∀ f : Punctured F → ℂ, IsTest f →
      T f = L (regularizedOrbitalIntegral ν f) := by
  letI : SecondCountableTopology Fˣ := (units_open (F := F)).isEmbedding.secondCountableTopology
  letI : LocallyCompactSpace Fˣ := (units_open (F := F)).locallyCompactSpace
  obtain ⟨T, hT⟩ := (L.comp (orbMap ν)).exists_extend
  have eval (f : Punctured F → ℂ) (hf : IsTest f) : T f = L (regularizedOrbitalIntegral ν f) :=
    LinearMap.congr_fun hT ⟨f, hf⟩
  refine ⟨T, ?_, eval⟩
  intro a b f hf
  change T (f ∘ pAct a b) = T f
  rw [eval _ ⟨hf.1.comp_continuous (pAct a b).continuous, hf.2.comp_homeomorph (pAct a b)⟩, eval _ hf]
  congr 1
  funext t
  unfold regularizedOrbitalIntegral
  change (∫ p, orbitalDifference (fun u => f (actPunctured a b u)) t p ∂ν.prod ν) = _
  simp_rw [orb_act]
  exact integral_mul_left_eq_self (orbitalDifference f t) (a,b)

end

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]

lemma test_prod {f : X → ℂ} {g : Y → ℂ} (hf : IsTest f) (hg : IsTest g) :
    IsTest (fun p : X × Y => f p.1 * g p.2) := by
  refine ⟨(hf.1.comp_continuous continuous_fst).mul (hg.1.comp_continuous continuous_snd),
    HasCompactSupport.of_support_subset_isCompact ((supp_compact hf).prod (supp_compact hg)) ?_⟩
  intro p hp
  exact ⟨fun h => hp (by simp [h]), fun h => hp (by simp [h])⟩

lemma test_slice {f : X × Y → ℂ} (hf : IsTest f) (x : X) :
    IsTest (fun y => f (x,y)) := by
  refine ⟨hf.1.comp_continuous (continuous_const.prodMk continuous_id),
    HasCompactSupport.of_support_subset_isCompact ((supp_compact hf).image continuous_snd) ?_⟩
  exact fun y hy => ⟨(x,y), hy, rfl⟩

lemma test_slice' {f : X × Y → ℂ} (hf : IsTest f) (y : Y) :
    IsTest (fun x => f (x,y)) :=
  test_slice ⟨hf.1.comp_continuous continuous_swap, hf.2.comp_homeomorph (Homeomorph.prodComm Y X)⟩ y

lemma slice_loc {f : X × Y → ℂ} (hf : IsTest f) :
    IsLocallyConstant (fun x y => f (x,y)) := by
  classical
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let K := Prod.snd '' support f
  have hc : IsCompact K := (supp_compact hf).image continuous_snd
  have h (y : K) : ∃ U V : Set _, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y.val ∈ V ∧
      ∀ a ∈ U, ∀ b ∈ V, f (a,b) = f (x,y.val) := by
    obtain ⟨U, V, hu, hv, hx, hy, hs⟩ :=
      isOpen_prod_iff.mp (hf.1.isOpen_fiber (f (x,y.val))) x y.val rfl
    exact ⟨U,V,hu,hv,hx,hy,fun a ha b hb => hs ⟨ha,hb⟩⟩
  choose U V hu hv hx hy hs using h
  obtain ⟨s, hsK⟩ := hc.elim_finite_subcover V hv (fun y hY => mem_iUnion.mpr ⟨⟨y,hY⟩, hy ⟨y,hY⟩⟩)
  refine ⟨⋂ i ∈ s, U i, isOpen_biInter_finset fun i _ => hu i,
    mem_iInter₂.mpr (fun i _ => hx i), ?_⟩
  intro z hz
  funext y
  by_cases hyK : y ∈ K
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hsK hyK)
    obtain ⟨his, hyi⟩ := mem_iUnion.mp hi
    exact (hs i z (mem_iInter₂.mp hz i his) y hyi).trans (hs i x (hx i) y hyi).symm
  · have hh (a : X) : f (a,y) = 0 := by
      by_contra hn
      exact hyK ⟨(a,y), hn, rfl⟩
    rw [hh, hh]

lemma exchange [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] (T : Functional Y) {f : X × Y → ℂ} (hf : IsTest f) :
    (∫ x, T (fun y => f (x,y)) ∂μ) = T (fun y => ∫ x, f (x,y) ∂μ) := by
  classical
  let S : X → Y → ℂ := fun x y => f (x,y)
  have hl : IsLocallyConstant S := slice_loc hf
  let K := Prod.fst '' support f
  have hc : IsCompact K := (supp_compact hf).image continuous_fst
  obtain ⟨I, hI⟩ := hc.elim_finite_subcover (fun q : Y → ℂ => {x | S x = q})
    hl.isOpen_fiber (fun x _ => mem_iUnion.mpr ⟨S x,rfl⟩)
  let J := I.erase 0
  have hJ (q : Y → ℂ) (hq : q ∈ J) : IsTest (bump {x | S x = q}) := by
    have hn := (Finset.mem_erase.mp hq).1
    apply bump_test (hc.of_isClosed_subset (hl.isClosed_fiber q) ?_) (hl.isOpen_fiber q)
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y, q y ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    exact ⟨(x,y), by simpa [S, show S x = q from hx] using (show S x y ≠ 0 by rw [show S x = q from hx]; exact hy), rfl⟩
  have form (x : X) : S x = ∑ q ∈ J, bump {z | S z = q} x • q := by
    by_cases h : S x = 0
    · rw [h]
      symm
      apply Finset.sum_eq_zero
      intro q hq
      have hn := (Finset.mem_erase.mp hq).1
      have hh : S x ≠ q := by rw [h]; exact Ne.symm hn
      simp [bump, hh]
    · have hK : x ∈ K := by
        obtain ⟨y, hy⟩ : ∃ y, S x y ≠ 0 := by
          by_contra! hh
          exact h (funext hh)
        exact ⟨(x,y), hy, rfl⟩
      obtain ⟨q,hq⟩ := mem_iUnion.mp (hI hK)
      obtain ⟨hqI,hxq⟩ := mem_iUnion.mp hq
      have hxJ : S x ∈ J := Finset.mem_erase.mpr ⟨h, by rwa [show S x = q from hxq]⟩
      rw [Finset.sum_eq_single_of_mem _ hxJ]
      · simp [bump]
      · intro q _ hn
        have hh : S x ≠ q := Ne.symm hn
        simp [bump, hh]
  have hi (q : Y → ℂ) (hq : q ∈ J) : Integrable (bump {x | S x = q}) μ :=
    (hJ q hq).1.continuous.integrable_of_hasCompactSupport (hJ q hq).2
  have lhs (x : X) : T (S x) = ∑ q ∈ J, bump {z | S z = q} x * T q := by
    conv_lhs => rw [form x]
    simp
  have rhs : (fun y => ∫ x, f (x,y) ∂μ) =
      ∑ q ∈ J, (∫ x, bump {z | S z = q} x ∂μ) • q := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∫ x, S x y ∂μ) = _
    simp_rw [fun x => congrFun (form x) y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_finset_sum _ (fun q hq => (hi q hq).mul_const _)]
    simp_rw [integral_mul_const]
  change (∫ x, T (S x) ∂μ) = _
  rw [rhs]
  simp_rw [lhs]
  rw [integral_finset_sum _ (fun q hq => (hi q hq).mul_const _)]
  simp [integral_mul_const]

end

lemma compact_open_emb {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    {e : X → Y} (he : Topology.IsOpenEmbedding e) {x : X} {U : Set X}
    (ho : IsOpen U) (hx : x ∈ U) :
    ∃ V, IsCompact V ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨W, hc, hw, hxw, hs⟩ := compact_open (he.isOpenMap _ ho) (mem_image_of_mem e hx)
  refine ⟨e ⁻¹' W, (he.isInducing.isCompact_iff).mpr ?_, hw.preimage he.continuous, hxw, ?_⟩
  · rw [image_preimage_eq_of_subset (hs.trans (image_subset_range _ _))]
    exact hc
  · intro y hy
    obtain ⟨z,hz,eq⟩ := hs hy
    exact he.injective eq ▸ hz

section
variable {G Q : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [TopologicalSpace Q] [T2Space Q] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (μ : Measure G) [Measure.IsHaarMeasure μ]

def shear : G × (G × Q) ≃ₜ G × (G × Q) where
  toFun p := (p.1, p.1 * p.2.1, p.2.2)
  invFun p := (p.1, p.1⁻¹ * p.2.1, p.2.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def shear' : G × (G × Q) ≃ₜ G × (G × Q) where
  toFun p := (p.2.1⁻¹ * p.1, p.1, p.2.2)
  invFun p := (p.2.1, p.2.1 * p.1⁻¹, p.2.2)
  left_inv p := by simp [mul_comm, mul_left_comm]
  right_inv p := by simp [mul_comm, mul_left_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma average (T : Functional (G × Q))
    (hT : ∀ a : G, ∀ f : G × Q → ℂ, IsTest f → T (fun p => f (a*p.1,p.2)) = T f)
    {b : G → ℂ} (hb : IsTest b) (hb1 : ∫ y, b y ∂μ = 1)
    {f : G × Q → ℂ} (hf : IsTest f) :
    T f = T (fun p => b p.1⁻¹ * ∫ z, f (z,p.2) ∂μ) := by
  let A : G × (G × Q) → ℂ := fun p => b p.1 * f (p.1*p.2.1,p.2.2)
  let B : G × (G × Q) → ℂ := fun p => b (p.2.1⁻¹*p.1) * f (p.1,p.2.2)
  have ha : IsTest A := ⟨(test_prod hb hf).1.comp_continuous shear.continuous,
    (test_prod hb hf).2.comp_homeomorph shear⟩
  have hb' : IsTest B := ⟨(test_prod hb hf).1.comp_continuous shear'.continuous,
    (test_prod hb hf).2.comp_homeomorph shear'⟩
  have htA (y : G) : T (fun p => A (y,p)) = b y * T f := by
    change T (b y • (fun p : G × Q => f (y*p.1,p.2))) = _
    rw [map_smul, hT]
    rfl
    exact hf
  let fi : G → G × Q → ℂ := fun z p => b p.1⁻¹ * f (z,p.2)
  have hfi (z : G) : IsTest (fi z) :=
    test_prod (show IsTest (b ∘ (Homeomorph.inv G)) from
      ⟨hb.1.comp_continuous continuous_inv, hb.2.comp_homeomorph (Homeomorph.inv G)⟩) (test_slice hf z)
  have htB (z : G) : T (fun p => B (z,p)) = T (fi z) := by
    convert hT z⁻¹ (fi z) (hfi z) using 2
    funext p
    have e : (z⁻¹ * p.1)⁻¹ = p.1⁻¹ * z := by simp
    simp [B, fi, e]
  have hAB : (fun p => ∫ y, A (y,p) ∂μ) = fun p => ∫ z, B (z,p) ∂μ := by
    funext p
    convert integral_mul_left_eq_self (μ := μ) (fun z => B (z,p)) p.1 using 2
    funext y
    simp [A,B,mul_comm p.1 y]
  have hi : IsTest (fun p : G × (G × Q) => fi p.1 p.2) := by
    let sw : G × (G × Q) ≃ₜ G × (G × Q) :=
      (Homeomorph.prodAssoc G G Q).symm.trans
        ((Homeomorph.prodComm G G).prodCongr (Homeomorph.refl Q) |>.trans
          (Homeomorph.prodAssoc G G Q))
    have h := test_prod
      (show IsTest (b ∘ (Homeomorph.inv G)) from
        ⟨hb.1.comp_continuous continuous_inv, hb.2.comp_homeomorph (Homeomorph.inv G)⟩) hf
    exact ⟨h.1.comp_continuous sw.continuous, h.2.comp_homeomorph sw⟩
  calc
    T f = ∫ y, T (fun p => A (y,p)) ∂μ := by
      simp_rw [htA]
      rw [integral_mul_const, hb1, one_mul]
    _ = T (fun p => ∫ y, A (y,p) ∂μ) := exchange μ T ha
    _ = T (fun p => ∫ z, B (z,p) ∂μ) := congrArg T hAB
    _ = ∫ z, T (fun p => B (z,p)) ∂μ := (exchange μ T hb').symm
    _ = ∫ z, T (fi z) ∂μ := by simp_rw [htB]
    _ = T (fun p => ∫ z, fi z p ∂μ) := exchange μ T hi
    _ = _ := by simp only [fi, integral_const_mul]

end

section
variable [TotallyDisconnectedSpace F] [SecondCountableTopology F]
  [MeasurableSpace Fˣ] [BorelSpace Fˣ]
variable (ν : Measure Fˣ) [Measure.IsHaarMeasure ν]

noncomputable def coordT (T : Functional (OpenTorus F)) : Functional ((Fˣ × Fˣ) × Fˣ) where
  toFun f := T (f ∘ coords.symm)
  map_add' f g := T.map_add (f ∘ coords.symm) (g ∘ coords.symm)
  map_smul' c f := T.map_smul c (f ∘ coords.symm)

lemma factor (T : Functional (OpenTorus F)) (hT : InvariantOnOpen T) :
    ∃ L : Functional Fˣ, ∀ f : OpenTorus F → ℂ, IsTest f →
      T f = L (fun t => ∫ p, f (coords (p,t)) ∂ν.prod ν) := by
  letI : SecondCountableTopology Fˣ := (units_open (F := F)).isEmbedding.secondCountableTopology
  letI : LocallyCompactSpace Fˣ := (units_open (F := F)).locallyCompactSpace
  let μ := ν.prod ν
  obtain ⟨U, hc, ho, hm, _⟩ := compact_open_emb
    ((units_open (F := F)).prodMap units_open) isOpen_univ
    (mem_univ (1 : Fˣ × Fˣ))
  let c : ℂ := (μ.real U : ℂ)
  have hn : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (ENNReal.toReal_pos (ne_of_gt (ho.measure_pos μ ⟨1,hm⟩)) hc.measure_lt_top.ne))
  let b : Fˣ × Fˣ → ℂ := c⁻¹ • bump U
  have hb : IsTest b := (tests _).smul_mem c⁻¹ (bump_test hc ho)
  have hb1 : ∫ y, b y ∂μ = 1 := by
    calc
      _ = c⁻¹ • (∫ y, bump U y ∂μ) := integral_smul c⁻¹ _
      _ = 1 := by rw [bump_integral μ ho]; exact inv_mul_cancel₀ hn
  let S := coordT T
  have hS (a : Fˣ × Fˣ) (f : (Fˣ × Fˣ) × Fˣ → ℂ) (hf : IsTest f) :
      S (fun p => f (a*p.1,p.2)) = S f := by
    change T ((fun p => f (a*p.1,p.2)) ∘ coords.symm) = T (f ∘ coords.symm)
    convert hT a.1 a.2 (f ∘ coords.symm)
      ⟨hf.1.comp_continuous coords.symm.continuous, hf.2.comp_homeomorph coords.symm⟩ using 2
    funext u
    have h := coords_act a (coords.symm u)
    rw [coords.apply_symm_apply] at h
    change f (a*(coords.symm u).1,(coords.symm u).2) = f (coords.symm (actOpen a.1 a.2 u))
    rw [← h, coords.symm_apply_apply]
  let L : Functional Fˣ :=
    { toFun := fun g => S (fun p => b p.1⁻¹ * g p.2)
      map_add' := fun f g => by
        rw [← S.map_add]
        congr 1
        funext p
        simp [mul_add]
      map_smul' := fun c g => by
        rw [← S.map_smul]
        congr 1
        funext p
        simp [mul_left_comm] }
  refine ⟨L, fun f hf => ?_⟩
  have eq := average μ S hS hb hb1
    (show IsTest (f ∘ coords) from ⟨hf.1.comp_continuous coords.continuous, hf.2.comp_homeomorph coords⟩)
  have hleft : S (f ∘ coords) = T f := by
    change T ((f ∘ coords) ∘ coords.symm) = T f
    congr 1
    funext p
    simp
  exact hleft ▸ eq

end

def oAct (a b : Fˣ) : OpenTorus F ≃ₜ OpenTorus F :=
  coords.symm.trans (((Homeomorph.mulLeft (a,b)).prodCongr (Homeomorph.refl Fˣ)).trans coords)

lemma oAct_eq (a b : Fˣ) (u : OpenTorus F) : oAct a b u = actOpen a b u := by
  change coords ((a,b) * (coords.symm u).1,(coords.symm u).2) = _
  rw [coords_act, coords.apply_symm_apply]

lemma ez_act (a b : Fˣ) (f : OpenTorus F → ℂ) :
    extendByZero (f ∘ oAct a b) = extendByZero f ∘ pAct a b := by
  classical
  funext u
  change extendByZero _ u = extendByZero f (actPunctured a b u)
  by_cases hx : u.val.1 = 0 <;> by_cases hy : u.val.2.1 = 0 <;>
    by_cases hz : u.val.2.2 = 0 <;>
    simp [extendByZero, actPunctured, hx, hy, hz, Units.ne_zero, mul_ne_zero,
      oAct_eq, actOpen, comp_apply, ← Units.val_mul]

lemma support_closed (T : Functional (Punctured F)) : IsClosed (supportOfRestriction T) := by
  classical
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  simp only [mem_compl_iff, supportOfRestriction, mem_setOf_eq, not_forall] at hu
  obtain ⟨V, hVo, huV, hv⟩ := hu
  exact Filter.mem_of_superset (hVo.mem_nhds huV) (fun v hvV h => hv (h V hVo hvV))

lemma support_act (T : Functional (Punctured F)) (hT : InvariantOnPunctured T)
    (a b : Fˣ) {u : OpenTorus F} (hu : u ∈ supportOfRestriction T) :
    oAct a b u ∈ supportOfRestriction T := by
  intro V hV huV
  let e := oAct a b
  obtain ⟨f, hf, hs, hv⟩ := hu (e ⁻¹' V) (hV.preimage e.continuous) huV
  let g := f ∘ e.symm
  have hg : IsTest g := ⟨hf.1.comp_continuous e.symm.continuous, hf.2.comp_homeomorph e.symm⟩
  have hc : g ∘ e = f := by funext v; simp [g]
  have hev := hT a b (extendByZero g) ((ez_eq (f := g)) ▸ test_extend (incl_open (F := F)) hg)
  have heq : T (extendByZero f) = T (extendByZero g) := by
    calc
      _ = T (extendByZero (g ∘ e)) := by rw [hc]
      _ = _ := by rw [ez_act]; exact hev
  refine ⟨g, hg, ?_, heq ▸ hv⟩
  intro v hv
  have ht := hs (show e.symm v ∈ support f from hv)
  simpa [e] using ht

lemma support_parameter (T : Functional (Punctured F)) (hT : InvariantOnPunctured T) :
    ∃ C : Set Fˣ, IsClosed C ∧ supportOfRestriction T = parameter ⁻¹' C := by
  let j : Fˣ → OpenTorus F := fun t => coords (1,t)
  have hj : Continuous j := coords.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨j ⁻¹' supportOfRestriction T, (support_closed T).preimage hj, ?_⟩
  ext u
  let p := coords.symm u
  have eq (g : Fˣ × Fˣ) (r : (Fˣ × Fˣ) × Fˣ) :
      oAct g.1 g.2 (coords r) = coords (g*r.1,r.2) := by rw [oAct_eq, coords_act]
  change u ∈ supportOfRestriction T ↔ j p.2 ∈ supportOfRestriction T
  have hu : coords p = u := coords.apply_symm_apply u
  constructor
  · intro h
    have e := eq p.1⁻¹ p
    have h' := support_act T hT (p.1⁻¹).1 (p.1⁻¹).2 h
    rw [← hu, e, inv_mul_cancel] at h'
    exact h'
  · intro h
    have h' := support_act T hT p.1.1 p.1.2 h
    change oAct p.1.1 p.1.2 (coords (1,p.2)) ∈ _ at h'
    rwa [eq, mul_one, show (p.1,p.2) = p from Prod.eta p, hu] at h'

section
variable [TotallyDisconnectedSpace F] [SecondCountableTopology F]
  [MeasurableSpace Fˣ] [BorelSpace Fˣ]
variable (ν : Measure Fˣ) [Measure.IsHaarMeasure ν]

lemma extension (T₀ : Functional (OpenTorus F)) (h : InvariantOnOpen T₀) :
    ∃ (T : Functional (Punctured F)) (L : Functional Fˣ), InvariantOnPunctured T ∧
      (∀ f : OpenTorus F → ℂ, IsTest f → T (extendByZero f) = T₀ f) ∧
      (∀ f : Punctured F → ℂ, IsTest f → T f = L (regularizedOrbitalIntegral ν f)) := by
  obtain ⟨L,hL⟩ := factor ν T₀ h
  obtain ⟨T,ht,he⟩ := build ν L
  refine ⟨T,L,ht,fun f hf => ?_,he⟩
  rw [he _ ((ez_eq (f := f)) ▸ test_extend (incl_open (F := F)) hf), hL f hf]
  congr 1
  funext t
  unfold regularizedOrbitalIntegral
  simp_rw [ez_orb]

lemma density (ψ : AddChar F ℂ) (hψ : Continuous ψ) :
    ∃ T : Functional (Punctured F), InvariantOnPunctured T ∧
      ∀ f : OpenTorus F → ℂ, IsTest f →
        T (extendByZero f) = ∫ u, f u * ψ (parameter u : F) ∂ν.prod (ν.prod ν) := by
  letI : SecondCountableTopology Fˣ := (units_open (F := F)).isEmbedding.secondCountableTopology
  letI : LocallyCompactSpace Fˣ := (units_open (F := F)).locallyCompactSpace
  let μ := ν.prod (ν.prod ν)
  let w : OpenTorus F → ℂ := fun u => ψ (parameter u : F)
  have hw : Continuous w := hψ.comp (units_open.continuous.comp coords.symm.continuous.snd)
  have hi (f : tests (OpenTorus F)) : Integrable (fun u => f.val u * w u) μ :=
    (f.property.1.continuous.mul hw).integrable_of_hasCompactSupport f.property.2.mul_right
  let D : tests (OpenTorus F) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ u, f.val u * w u ∂μ
      map_add' := fun f g => by
        change (∫ u, (f.val u + g.val u) * w u ∂μ) = _
        simp_rw [add_mul]
        exact integral_add (hi f) (hi g)
      map_smul' := fun c f => by
        change (∫ u, (c * f.val u) * w u ∂μ) = _
        simp_rw [mul_assoc]
        exact integral_const_mul c _ }
  obtain ⟨T₀,h₀⟩ := D.exists_extend
  have ev (f : OpenTorus F → ℂ) (hf : IsTest f) : T₀ f = ∫ u, f u * w u ∂μ :=
    LinearMap.congr_fun h₀ ⟨f,hf⟩
  have hinv : InvariantOnOpen T₀ := by
    intro a b f hf
    have hg : IsTest (fun u => f (actOpen a b u)) := by
      rw [show (fun u => f (actOpen a b u)) = f ∘ oAct a b from funext (fun u => congrArg f (oAct_eq a b u).symm)]
      exact (show IsTest (f ∘ oAct a b) from
          ⟨hf.1.comp_continuous (oAct a b).continuous, hf.2.comp_homeomorph (oAct a b)⟩)
    rw [ev _ hg, ev _ hf]
    have wact (u : OpenTorus F) : w (actOpen a b u) = w u := by
      have e : parameter (actOpen a b u) = parameter u := by
        have he := coords_act (a,b) (coords.symm u)
        rw [coords.apply_symm_apply] at he
        rw [← he]
        exact congrArg Prod.snd (coords.symm_apply_apply ((a,b) * (coords.symm u).1,(coords.symm u).2))
      simp only [w, e]
    letI : (ν.prod (ν.prod ν)).IsMulLeftInvariant := ⟨fun g =>
      ((measurePreserving_mul_left ν g.1).prod
        ((measurePreserving_mul_left ν g.2.1).prod (measurePreserving_mul_left ν g.2.2))).map_eq⟩
    simpa only [show ∀ u : OpenTorus F, (a,b,a*b) * u = actOpen a b u from fun _ => rfl, wact] using
      integral_mul_left_eq_self (μ := ν.prod (ν.prod ν)) (fun u => f u * w u) (a,b,a*b)
  obtain ⟨T,L,ht,he,_⟩ := extension ν T₀ hinv
  exact ⟨T,ht,fun f hf => (he f hf).trans (ev f hf)⟩

end

lemma full_measure {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (C : Set X) (hC : IsClosed C) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ Cᶜ = 0 ∧
      ∀ V : Set X, IsOpen V → (V ∩ C).Nonempty → 0 < μ V := by
  classical
  by_cases hn : C.Nonempty
  · haveI : Nonempty C := ⟨⟨hn.choose, hn.choose_spec⟩⟩
    obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq C
    let m (n : ℕ) : Measure X := ((2 : ENNReal)⁻¹ ^ n) • Measure.dirac (s n).val
    let μ := Measure.sum m
    have app {V : Set X} (hV : MeasurableSet V) :
        μ V = ∑' n : ℕ, (2 : ENNReal)⁻¹ ^ n * V.indicator 1 (s n).val := by
      rw [Measure.sum_apply _ hV]
      simp only [m, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hV]
    refine ⟨μ, ⟨?_⟩, ?_, ?_⟩
    · rw [app MeasurableSet.univ]
      simp only [indicator_univ, Pi.one_apply, mul_one, ENNReal.tsum_geometric]
      exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr
        (ne_of_gt (tsub_pos_of_lt ENNReal.one_half_lt_one)))
    · rw [app hC.isOpen_compl.measurableSet, ENNReal.tsum_eq_zero]
      intro n
      simp [indicator_of_notMem, (s n).property]
    · intro V hV hv
      obtain ⟨x,hxV,hxC⟩ := hv
      obtain ⟨n,hn⟩ := hs.exists_mem_open (hV.preimage continuous_subtype_val)
        ⟨⟨x,hxC⟩,hxV⟩
      rw [app hV.measurableSet]
      apply lt_of_lt_of_le _ (ENNReal.le_tsum n)
      have hh : (s n).val ∈ V := hn
      simp only [indicator_of_mem hh, Pi.one_apply, mul_one]
      exact bot_lt_iff_ne_bot.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
  · have h : C = ∅ := by simpa [nonempty_iff_ne_empty] using hn
    subst C
    exact ⟨0, inferInstance, by simp, by simp⟩

lemma push_test {G Q : Type*} [TopologicalSpace G] [TopologicalSpace Q] [T2Space G] [T2Space Q]
    [MeasurableSpace G] (μ : Measure G) {f : G × Q → ℂ} (hf : IsTest f) :
    IsTest (fun t => ∫ p, f (p,t) ∂μ) := by
  have hs : IsTest (f ∘ Homeomorph.prodComm Q G) :=
    ⟨hf.1.comp_continuous continuous_swap, hf.2.comp_homeomorph (Homeomorph.prodComm Q G)⟩
  refine ⟨(slice_loc hs).comp (fun g : G → ℂ => ∫ p, g p ∂μ), ?_⟩
  apply HasCompactSupport.intro ((supp_compact hf).image continuous_snd)
  intro t ht
  have hz (p : G) : f (p,t) = 0 := by
    by_contra hn
    exact ht ⟨(p,t), hn, rfl⟩
  simp [hz]

section
variable [TotallyDisconnectedSpace F] [SecondCountableTopology F]
  [MeasurableSpace Fˣ] [BorelSpace Fˣ]
variable (ν : Measure Fˣ) [Measure.IsHaarMeasure ν]

lemma realize (ν : Measure Fˣ) [Measure.IsHaarMeasure ν] (C : Set Fˣ) (hC : IsClosed C) :
    ∃ T : Functional (Punctured F), InvariantOnPunctured T ∧
      supportOfRestriction T = parameter ⁻¹' C := by
  classical
  letI : SecondCountableTopology Fˣ := (units_open (F := F)).isEmbedding.secondCountableTopology
  letI : LocallyCompactSpace Fˣ := (units_open (F := F)).locallyCompactSpace
  obtain ⟨μ,hμ,hnull,hpos⟩ := full_measure C hC
  letI : IsFiniteMeasure μ := hμ
  let D : tests Fˣ →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f.val x ∂μ
      map_add' := fun f g => integral_add
        (f.property.1.continuous.integrable_of_hasCompactSupport f.property.2)
        (g.property.1.continuous.integrable_of_hasCompactSupport g.property.2)
      map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨L,hL⟩ := D.exists_extend
  have ev (f : Fˣ → ℂ) (hf : IsTest f) : L f = ∫ t, f t ∂μ :=
    LinearMap.congr_fun hL ⟨f,hf⟩
  obtain ⟨T,ht,he⟩ := build ν L
  have hev (f : OpenTorus F → ℂ) (hf : IsTest f) :
      T (extendByZero f) = ∫ t, (∫ p, f (coords (p,t)) ∂ν.prod ν) ∂μ := by
    rw [he _ ((ez_eq (f := f)) ▸ test_extend (incl_open (F := F)) hf)]
    unfold regularizedOrbitalIntegral
    simp_rw [ez_orb]
    exact ev _ (push_test _ (show IsTest (f ∘ coords) from
      ⟨hf.1.comp_continuous coords.continuous, hf.2.comp_homeomorph coords⟩))
  refine ⟨T,ht,?_⟩
  ext u
  change u ∈ supportOfRestriction T ↔ parameter u ∈ C
  constructor
  · intro hu
    by_contra hn
    let V := parameter ⁻¹' Cᶜ
    have hv : IsOpen V := hC.isOpen_compl.preimage coords.symm.continuous.snd
    obtain ⟨f,hf,hs,hnz⟩ := hu V hv hn
    apply hnz
    rw [hev _ hf]
    have ha : ∀ᵐ t ∂μ, t ∈ C := ae_iff.mpr hnull
    rw [integral_congr_ae (g := fun _ => 0) ?_, integral_zero]
    filter_upwards [ha] with t htC
    have hz (p : Fˣ × Fˣ) : f (coords (p,t)) = 0 := by
      by_contra hn
      exact (hs hn : parameter (coords (p,t)) ∉ C)
        (show (coords.symm (coords (p,t))).2 ∈ C by rwa [coords.symm_apply_apply])
    simp [hz]
  · intro hu V hv huV
    let r := coords.symm u
    have hpre : IsOpen (coords ⁻¹' V) := hv.preimage coords.continuous
    have hr : r ∈ coords ⁻¹' V := by
      change coords (coords.symm u) ∈ V
      rwa [coords.apply_symm_apply]
    obtain ⟨U,W,hoU,hoW,hrU,hrW,hUW⟩ := isOpen_prod_iff.mp hpre r.1 r.2 hr
    obtain ⟨A,hcA,hoA,hrA,hAU⟩ := compact_open_emb
      ((units_open (F := F)).prodMap units_open) hoU hrU
    obtain ⟨B,hcB,hoB,hrB,hBW⟩ := compact_open_emb (units_open (F := F)) hoW hrW
    let f : OpenTorus F → ℂ := (fun p : (Fˣ × Fˣ) × Fˣ => bump A p.1 * bump B p.2) ∘ coords.symm
    have htests := test_prod (bump_test hcA hoA) (bump_test hcB hoB)
    have hf : IsTest f := ⟨htests.1.comp_continuous coords.symm.continuous,
      htests.2.comp_homeomorph coords.symm⟩
    refine ⟨f,hf,?_,?_⟩
    · intro v hvf
      have hA : (coords.symm v).1 ∈ A := by
        by_contra hn
        exact hvf (by simp [f,bump,hn])
      have hB : (coords.symm v).2 ∈ B := by
        by_contra hn
        exact hvf (by simp [f,bump,hn])
      have hh := hUW (show coords.symm v ∈ U ×ˢ W from ⟨hAU hA,hBW hB⟩)
      change coords (coords.symm v) ∈ V at hh
      rwa [coords.apply_symm_apply] at hh
    · rw [hev _ hf]
      simp only [f, comp_apply, coords.symm_apply_apply]
      simp_rw [integral_mul_const, bump_integral (ν.prod ν) hoA, integral_const_mul, bump_integral μ hoB]
      exact mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (ENNReal.toReal_pos
          (ne_of_gt (hoA.measure_pos (ν.prod ν) ⟨r.1,hrA⟩)) hcA.measure_lt_top.ne)))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (ENNReal.toReal_pos
          (ne_of_gt (hpos B hoB ⟨r.2,hrB,hu⟩)) hcB.measure_lt_top.ne)))

end

end Proof279930

theorem OMA.solution : type_of% @OMA.S_mo_279930.main := by
  intro F _ _ _ _ _ _ ν _
  exact ⟨fun f hf t => Proof279930.orb_int ν hf t, Proof279930.extension ν,
    Proof279930.support_parameter, Proof279930.realize ν, Proof279930.density ν⟩
