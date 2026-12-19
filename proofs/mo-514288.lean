import OMAStatements.S_mo_514288
import Mathlib
open OMA.S_mo_514288 MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace OMA_Helpers
abbrev U := Icc (0:ℝ) 1
abbrev D := Ioo (0:ℝ) 1

structure Profile where
  l : ℝ
  r : ℝ
  v : ℝ
  m : ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  s : ℝ → ℝ
  lr : l < r
  vp : 0 < v
  fc : Continuous f
  gc : Continuous g
  fl : ∀ x, x ≤ l → f x = 0
  fr : ∀ x, r ≤ x → f x = v
  gl : g l = 0
  gr : g r = m
  sp : ∀ x ∈ Ioo l r, 0 < s x
  fd : ∀ x ∈ Ioo l r, HasDerivAt f (s x) x
  gd : ∀ x ∈ Ioo l r, HasDerivAt g (x * s x) x

structure Quant (P : Profile) where
  q : ℝ → ℝ
  c : ContinuousOn q U
  left : q 0 = P.l
  right : q 1 = P.r
  mem : ∀ t ∈ D, q t ∈ Ioo P.l P.r
  d : ∀ t ∈ D, HasDerivAt q (P.v / P.s (q t)) t

lemma quant (P : Profile) : Nonempty (Quant P) := by
  classical
  let f := fun x => P.f x / P.v
  have c : Continuous f := P.fc.div_const _
  have l : f P.l = 0 := by simp [f,P.fl _ le_rfl]
  have r : f P.r = 1 := by simp [f,P.fr _ le_rfl,P.vp.ne']
  have sm : StrictMonoOn f (Icc P.l P.r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) c.continuousOn ?_
    rw [interior_Icc]
    intro x hx
    rw [((P.fd x hx).div_const P.v).deriv]
    exact div_pos (P.sp x hx) P.vp
  have hl := left_mem_Icc.mpr P.lr.le
  have hr := right_mem_Icc.mpr P.lr.le
  have maps : MapsTo f (Icc P.l P.r) U := fun x hx =>
    ⟨l ▸ sm.monotoneOn hl hx hx.1, r ▸ sm.monotoneOn hx hr hx.2⟩
  have sur : SurjOn f (Icc P.l P.r) U := by
    simpa only [l,r,SurjOn,U] using intermediate_value_Icc P.lr.le c.continuousOn
  let e := (show Continuous (⇑(Equiv.ofBijective (maps.restrict f _ _)
      (show BijOn f (Icc P.l P.r) U from ⟨maps,sm.injOn,sur⟩).bijective)) from
    (c.comp continuous_subtype_val).subtype_mk _).homeoOfEquivCompactToT2
  let q := fun t => if h : t ∈ U then (e.symm ⟨t,h⟩).val else P.l
  have qc : ContinuousOn q U := by
    rw [continuousOn_iff_continuous_restrict]
    convert continuous_subtype_val.comp e.symm.continuous using 1
    ext x; simp only [domRestrict_apply,q,dif_pos x.property,Function.comp_apply]
  have hq (t) (ht : t ∈ U) : q t ∈ Icc P.l P.r ∧ f (q t) = t := by
    dsimp [q]; rw [dif_pos ht]
    exact ⟨Subtype.property _, congrArg Subtype.val (e.apply_symm_apply ⟨t,ht⟩)⟩
  have hi (t) (ht : t ∈ D) : q t ∈ Ioo P.l P.r := by
    obtain ⟨hm,he⟩ := hq t (Ioo_subset_Icc_self ht)
    exact ⟨(sm.lt_iff_lt hl hm).mp (by rw [l,he]; exact ht.1),
      (sm.lt_iff_lt hm hr).mp (by rw [r,he]; exact ht.2)⟩
  obtain ⟨h0,e0⟩ := hq 0 (by simp [U])
  obtain ⟨h1,e1⟩ := hq 1 (by simp [U])
  refine ⟨⟨q,qc,sm.injOn h0 hl (e0.trans l.symm),sm.injOn h1 hr (e1.trans r.symm),hi,?_⟩⟩
  intro t ht
  have hn := Icc_mem_nhds ht.1 ht.2
  rw [← inv_div]
  exact HasDerivAt.of_local_left_inverse (qc.continuousAt hn)
    ((P.fd _ (hi _ ht)).div_const _) (div_pos (P.sp _ (hi _ ht)) P.vp).ne'
    (eventually_of_mem hn fun x hx => (hq x hx).2)

lemma grow {f : ℝ → ℝ} (hc : ContinuousOn f U) (d : ℝ)
    (hd : ∀ t ∈ D, ∃ a, HasDerivAt f a t ∧ d ≤ a) :
    d ≤ f 1 - f 0 ∧ (f 1 - f 0 ≤ d → ∀ t ∈ D, HasDerivAt f d t) := by
  let g := fun t => f t - d*t
  have H (t) (ht : t ∈ interior U) : DifferentiableAt ℝ g t ∧ 0 ≤ deriv g t := by
    rw [U,interior_Icc] at ht
    obtain ⟨a,ha,hle⟩ := hd t ht
    have h := ha.sub ((hasDerivAt_id' t).const_mul d)
    exact ⟨h.differentiableAt,by rw [show deriv g t = _ from h.deriv]; linarith⟩
  have hm : MonotoneOn g U := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (hc.sub (continuousOn_const.mul continuousOn_id)) (fun x hx => (H x hx).1.differentiableWithinAt)
    (fun x hx => (H x hx).2)
  have h0 : (0:ℝ) ∈ U := by simp [U]
  have h1 : (1:ℝ) ∈ U := by simp [U]
  constructor
  · have := hm h0 h1 zero_le_one
    dsimp [g] at this; linarith
  intro he t ht
  have eq : f =ᶠ[𝓝 t] fun x => f 0 + d*x := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
    have h := hm h0 hx hx.1
    have j := hm hx h1 hx.2
    dsimp [g] at h j
    linarith
  simpa using (((hasDerivAt_id' t).const_mul d).const_add (f 0)).congr_of_eventuallyEq eq

lemma flat {f : ℝ → ℝ} (hc : ContinuousOn f U)
    (hd : ∀ t ∈ D, HasDerivAt f 0 t) (x : ℝ) (hx : x ∈ U) : f x = f 0 := by
  have H (g : ℝ → ℝ) (c : ContinuousOn g U) (d : ∀ t ∈ D, HasDerivAt g 0 t) :
      g 0 ≤ g x := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) c _ _ (by simp) hx hx.1
    · rw [interior_Icc]; exact fun t ht => (d t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; exact fun t ht => (d t ht).deriv.ge
  exact le_antisymm (neg_le_neg_iff.mp (H (-f) hc.neg (fun t ht => by simpa using (hd t ht).neg))) (H f hc hd)

lemma am {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (h : x*y ≤ z^2) :
    Real.sqrt (a*b) ≤ z*((a/x+b/y)/2) ∧
    (z*((a/x+b/y)/2) ≤ Real.sqrt (a*b) → a/x = b/y) := by
  have he : x*y*(a/x)*(b/y) = a*b := by field_simp
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (div_pos ha hx).le) (div_pos hb hy).le
  rw [he] at ht
  have hh : a*b ≤ (z*((a/x+b/y)/2))^2 := by
    nlinarith [sq_nonneg (z*(a/x-b/y))]
  refine ⟨(Real.sqrt_le_iff.mpr ⟨by positivity,hh⟩),fun hl => ?_⟩
  have hu := pow_le_pow_left₀ (by positivity) hl 2
  rw [Real.sq_sqrt (by positivity)] at hu
  have : z*(a/x-b/y) = 0 := by nlinarith [sq_nonneg (z*(a/x-b/y))]
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hz.ne')

lemma pbm (A B C : Profile)
    (h : ∀ x ∈ Ioo A.l A.r, ∀ y ∈ Ioo B.l B.r,
      (x+y)/2 ∈ Ioo C.l C.r ∧ A.s x * B.s y ≤ C.s ((x+y)/2)^2) :
    Real.sqrt (A.v*B.v) ≤ C.v ∧ (C.v ≤ Real.sqrt (A.v*B.v) →
      B.r - A.r = B.m/B.v - A.m/A.v) := by
  obtain ⟨p⟩ := quant A
  obtain ⟨q⟩ := quant B
  let u := fun t => (p.q t + q.q t)/2
  let d := Real.sqrt (A.v*B.v)
  have hc : ContinuousOn (C.f ∘ u) U := C.fc.comp_continuousOn ((p.c.add q.c).div_const _)
  have hd (t) (ht : t ∈ D) :
      HasDerivAt (C.f ∘ u) (C.s (u t) * ((A.v/A.s (p.q t) + B.v/B.s (q.q t))/2)) t ∧
      d ≤ C.s (u t) * ((A.v/A.s (p.q t) + B.v/B.s (q.q t))/2) ∧
      (C.s (u t) * ((A.v/A.s (p.q t) + B.v/B.s (q.q t))/2) ≤ d →
        A.v/A.s (p.q t) = B.v/B.s (q.q t)) := by
    obtain ⟨hi,he⟩ := h _ (p.mem _ ht) _ (q.mem _ ht)
    exact ⟨(C.fd _ hi).comp t (((p.d _ ht).add (q.d _ ht)).div_const _),
      am A.vp B.vp (A.sp _ (p.mem _ ht)) (B.sp _ (q.mem _ ht)) (C.sp _ hi) he⟩
  have hh := grow hc d (fun t ht => ⟨_,(hd t ht).1,(hd t ht).2.1⟩)
  have bd : (C.f ∘ u) 1 - (C.f ∘ u) 0 ≤ C.v := by
    have mono : Monotone C.f := by
      intro x y hxy
      have sm := strictMonoOn_of_deriv_pos (convex_Icc C.l C.r) C.fc.continuousOn
        (by rw [interior_Icc]; intro t ht; rw [(C.fd t ht).deriv]; exact C.sp t ht)
      have clip (z : ℝ) : C.f (max C.l (min C.r z)) = C.f z := by
        rcases le_total z C.l with hz|hz
        · rw [min_eq_right (hz.trans C.lr.le),max_eq_left hz,C.fl _ le_rfl,C.fl _ hz]
        rw [max_eq_right (le_min C.lr.le hz)]
        rcases le_total z C.r with hr|hr
        · rw [min_eq_right hr]
        rw [min_eq_left hr,C.fr _ le_rfl,C.fr _ hr]
      rw [← clip x,← clip y]
      exact sm.monotoneOn ⟨le_max_left _ _,max_le C.lr.le (min_le_left _ _)⟩
        ⟨le_max_left _ _,max_le C.lr.le (min_le_left _ _)⟩ (by gcongr)
    have h0 : 0 ≤ C.f (u 0) := (C.fl _ (min_le_left C.l (u 0))).symm.le.trans (mono (min_le_right _ _))
    have h1 : C.f (u 1) ≤ C.v := (mono (le_max_right C.r (u 1))).trans_eq (C.fr _ (le_max_left _ _))
    simp only [Function.comp_apply]; linarith
  refine ⟨hh.1.trans bd,fun hv => ?_⟩
  have he (t) (ht : t ∈ D) : HasDerivAt (fun x => q.q x - p.q x) 0 t := by
    have z := (hd t ht).2.2 (((hd t ht).1.unique (hh.2 (bd.trans hv) t ht)).le)
    simpa [z] using! (q.d _ ht).sub (p.d _ ht)
  let r := B.r-A.r
  have eq (t) (ht : t ∈ D) : q.q t - p.q t = r := by
    have hf := flat (q.c.sub p.c) he
    exact (hf t (Ioo_subset_Icc_self ht)).trans ((hf 1 (by simp [U])).symm.trans (by simp [r,q.right,p.right]))
  have mom (X : Profile) (w : Quant X) (t) (ht : t ∈ D) :
      HasDerivAt (fun x => X.g (w.q x)/X.v) (w.q t) t := by
    have hsp := X.sp _ (w.mem _ ht)
    have hvp := X.vp
    convert (((X.gd _ (w.mem _ ht)).comp t (w.d _ ht)).div_const X.v) using 1 <;> first | rfl | field_simp
  have z := flat (f := fun t => B.g (q.q t)/B.v - A.g (p.q t)/A.v - t*r)
    (((B.gc.comp_continuousOn q.c).div_const _ |>.sub
      ((A.gc.comp_continuousOn p.c).div_const _)).sub (continuousOn_id.mul continuousOn_const))
    (by intro t ht; simpa [eq t ht] using! ((mom B q t ht).sub (mom A p t ht)).sub ((hasDerivAt_id' t).mul_const r)) 1 (by simp [U])
  simp [p.right,q.right,p.left,q.left,A.gr,B.gr,A.gl,B.gl,r] at z
  linarith

section slices
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
def sl (K : Set (ℝ × F)) (t : ℝ) := {y | (t,y) ∈ K}
def area (K : Set (ℝ × F)) (t : ℝ) := volume.real (sl K t)

lemma sk {K : Set (ℝ × F)} (hk : IsCompact K) (t : ℝ) : IsCompact (sl K t) :=
  (hk.image continuous_snd).of_isClosed_subset (hk.isClosed.preimage (continuous_const.prodMk continuous_id))
    (fun y hy => ⟨(t,y),hy,rfl⟩)

lemma sc {K : Set (ℝ × F)} (hc : Convex ℝ K) (t : ℝ) : Convex ℝ (sl K t) := by
  intro x hx y hy a b ha hb he
  have h := hc (show (t,x) ∈ K from hx) (show (t,y) ∈ K from hy) ha hb he
  change (a*t+b*t,a • x + b • y) ∈ K at h
  rwa [← add_mul,he,one_mul] at h

lemma ca {K : Set (ℝ × F)} (hk : IsCompact K) (hc : Convex ℝ K) {t : ℝ}
    (ht : t ∈ Prod.fst '' interior K) : 0 < area K t ∧ ContinuousAt (area K) t := by
  obtain ⟨⟨u,x⟩,hx,rfl⟩ := ht
  change 0 < area K u ∧ ContinuousAt (area K) u
  have ho : IsOpen (sl (interior K) u) := isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  have incl : sl K u ⊆ closure (sl (interior K) u) := by
    intro y hy
    have H : Tendsto (fun r : ℝ => r • x + (1-r) • y) (𝓝[>] 0) (𝓝 y) := by
      simpa [ContinuousWithinAt] using (show Continuous (fun r : ℝ => r • x + (1-r) • y) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0)
    refine mem_closure_of_tendsto H ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with r hr h1
    have h := hc.combo_interior_self_mem_interior hx (show (u,y) ∈ K from hy)
      (show 0 < r from hr) (sub_nonneg.mpr (le_of_lt h1)) (by ring)
    change (r*u+(1-r)*u,r • x + (1-r) • y) ∈ interior K at h
    rwa [show r*u+(1-r)*u = u by ring] at h
  constructor
  · exact ENNReal.toReal_pos (ne_of_gt ((ho.measure_pos volume ⟨x,hx⟩).trans_le
      (measure_mono (show sl (interior K) u ⊆ sl K u from fun z h => @interior_subset _ _ K (u,z) h))))
      (sk hk u).measure_lt_top.ne
  refine (ENNReal.tendsto_toReal ((sk hk u).measure_lt_top (μ := volume)).ne).comp
    (show Tendsto (fun d => volume (sl K d)) (𝓝 u) (𝓝 (volume (sl K u))) from ?_)
  apply tendsto_measure_of_ae_tendsto_indicator (𝓝 u) (sk hk u).measurableSet
    (fun d => (sk hk d).measurableSet) (hk.image continuous_snd).measurableSet
    (hk.image continuous_snd).measure_lt_top.ne
  · exact Eventually.of_forall fun d y hy => ⟨(d,y),hy,rfl⟩
  have h : ∀ᵐ y ∂volume, y ∉ frontier (sl (interior K) u) :=
    ae_iff.mpr (by simpa using (sc hc.interior u).addHaar_frontier volume)
  filter_upwards [h] with y hy
  have c : Continuous (fun d : ℝ => (d,y)) := by fun_prop
  by_cases hm : y ∈ sl K u
  · have hi : (u,y) ∈ interior K := by
      by_contra hn
      exact hy ⟨incl hm,fun h => hn (interior_subset (s := sl (interior K) u) h)⟩
    filter_upwards [c.continuousAt.eventually (isOpen_interior.mem_nhds hi)] with d hd
    exact iff_of_true (@interior_subset _ _ K (d,y) hd) hm
  filter_upwards [c.continuousAt.eventually (hk.isClosed.isOpen_compl.mem_nhds
    (show (u,y) ∈ Kᶜ from hm))] with d hd
  exact iff_of_false hd hm
end slices

def cum (f : ℝ → ℝ) (x : ℝ) := ∫ t in Iic x, f t

lemma cder {f : ℝ → ℝ} (h : Integrable f) : Continuous (cum f) ∧
    ∀ x, ContinuousAt f x → HasDerivAt (cum f) (f x) x := by
  have eq : cum f = fun x => (∫ t in (0:ℝ)..x, f t) + cum f 0 := by
    funext x
    exact (sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      (h.integrableOn (s := Iic 0)) (h.integrableOn (s := Iic x))))
  rw [eq]
  exact ⟨(h.continuous_primitive 0).add continuous_const,fun x hx =>
    (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable)
      h.aestronglyMeasurable.stronglyMeasurableAtFilter hx).add_const _⟩

section prod
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

lemma cav {K : Set (ℝ × F)} (hk : IsCompact K) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun t => f t * area K t) ∧
    (∫ z in K, f z.1) = ∫ t, f t * area K t := by
  have hi := ((hf.comp (continuous_fst (Y := F))).continuousOn.integrableOn_compact hk
    (μ := volume)).integrable_indicator hk.measurableSet
  rw [Measure.volume_eq_prod] at hi
  have e : (fun t => ∫ y, K.indicator (f ∘ Prod.fst) (t,y)) = fun t => f t * area K t := by
    funext t
    have eq : (fun y => K.indicator (f ∘ Prod.fst) (t,y)) =
        (sl K t).indicator (fun _ => f t) := rfl
    rw [eq,integral_indicator (sk hk _).measurableSet,setIntegral_const,smul_eq_mul,mul_comm]
    rfl
  rw [← e,Measure.volume_eq_prod,← integral_indicator hk.measurableSet]
  exact ⟨hi.integral_prod_left,integral_prod _ hi⟩

lemma prf {K : Set (ℝ × F)} (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    ∃ P : Profile, P.v = volume.real K ∧ P.m = (∫ z in K, z.1) ∧ P.s = area K ∧
      IsLeast (Prod.fst '' K) P.l ∧ IsGreatest (Prod.fst '' K) P.r := by
  have hn := (hi.mono interior_subset).image (@Prod.fst ℝ F)
  obtain ⟨l,hl⟩ := (hk.image continuous_fst).exists_isLeast hn
  obtain ⟨r,hr⟩ := (hk.image continuous_fst).exists_isGreatest hn
  have ho : IsOpen (Prod.fst '' interior K) := isOpenMap_fst _ isOpen_interior
  have hsub : Prod.fst '' interior K ⊆ Ioo l r := by
    rw [← interior_Icc]
    exact interior_maximal (fun t ht =>
      ⟨hl.2 (image_mono interior_subset ht),hr.2 (image_mono interior_subset ht)⟩) ho
  have hne := (hi.image (@Prod.fst ℝ F))
  have lr := nonempty_Ioo.mp (hne.mono hsub)
  have he : Ioo l r ⊆ Prod.fst '' interior K := by
    have ci : Convex ℝ (Prod.fst '' interior K) := hc.interior.linear_image (LinearMap.fst _ _ _)
    have ck : Convex ℝ (Prod.fst '' K) := hc.linear_image (LinearMap.fst _ _ _)
    have h : Icc l r ⊆ closure (Prod.fst '' interior K) := by
      refine (ck.ordConnected.out hl.1 hr.1).trans ?_
      apply Subset.trans _ (image_closure_subset_closure_image continuous_fst)
      rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
      exact image_mono subset_closure
    have hh := interior_mono h
    rwa [interior_Icc,ci.interior_closure_eq_interior_of_nonempty_interior
      (ho.interior_eq.symm ▸ hne), ho.interior_eq] at hh
  have hz (t) (ht : t ∉ Icc l r) : area K t = 0 := by
    have h : sl K t = ∅ := eq_empty_of_forall_notMem fun y hy =>
      ht ⟨hl.2 ⟨(t,y),hy,rfl⟩,hr.2 ⟨(t,y),hy,rfl⟩⟩
    simp [area,h]
  have z (x) (hx : x ≤ l) (f : ℝ → ℝ) (hf : ∀ t, area K t = 0 → f t = 0) : cum f x = 0 := by
    rw [cum,integral_Iic_eq_integral_Iio]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hf t (hz t
      (fun h => (lt_of_lt_of_le ht hx).not_ge h.1))
  have v (x) (hx : r ≤ x) (f : ℝ → ℝ) (hf : ∀ t, area K t = 0 → f t = 0) :
      cum f x = ∫ t, f t := setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    hf t (hz t (fun h => ht (h.2.trans hx)))
  have a : Integrable (area K) ∧ volume.real K = ∫ t, area K t := by
    simpa using cav hk (fun _ => 1) continuous_const
  have b := cav hk id continuous_id
  have pos := ENNReal.toReal_pos (ne_of_gt ((isOpen_interior.measure_pos volume hi).trans_le
    (measure_mono interior_subset))) (hk.measure_lt_top (μ := volume)).ne
  refine ⟨⟨l,r,volume.real K,_,cum (area K),cum (fun x => x * area K x),area K,
    lr,pos,(cder a.1).1,(cder b.1).1,fun x hx => z x hx _ (fun _ h => h),
    fun x hx => (v x hx _ (fun _ h => h)).trans a.2.symm,
    z _ le_rfl _ (fun _ h => mul_eq_zero_of_right _ h),
    (v _ le_rfl _ (fun _ h => mul_eq_zero_of_right _ h)).trans b.2.symm,
    fun t ht => (ca hk hc (he ht)).1,
    fun t ht => (cder a.1).2 t (ca hk hc (he ht)).2,
    fun t ht => (cder b.1).2 t (continuousAt_id.mul (ca hk hc (he ht)).2)⟩,
    rfl,rfl,rfl,hl,hr⟩
end prod

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
section mid
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
def Mix (A B C : Set X) := ∀ x ∈ A, ∀ y ∈ B, (1/2:ℝ) • (x+y) ∈ C
def Good (K : Set X) := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
def BM (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X] :=
  ∀ A B C : Set X, Good A → Good B → Good C → Mix A B C →
    Real.sqrt (volume.real A * volume.real B) ≤ volume.real C

lemma Good.pre {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set X} (h : Good K) (e : Y ≃L[ℝ] X) : Good (e ⁻¹' K) := by
  refine ⟨e.toHomeomorph.isCompact_preimage.mpr h.1,h.2.1.linear_preimage e.toLinearMap,?_⟩
  rw [← e.isOpenMap.preimage_interior_eq_interior_preimage e.continuous]
  exact h.2.2.preimage e.surjective

lemma Mix.pre {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A B C : Set X} (h : Mix A B C) (e : Y ≃L[ℝ] X) :
    Mix (e ⁻¹' A) (e ⁻¹' B) (e ⁻¹' C) := by
  intro x hx y hy
  rw [mem_preimage,map_smul,map_add]
  exact h _ hx _ hy

lemma gpos [BorelSpace X] [FiniteDimensional ℝ X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    {K : Set X} (hk : IsCompact K) (hc : Convex ℝ K) (hp : 0 < volume.real K) : Good K := by
  refine ⟨hk,hc,?_⟩
  by_contra h
  have he := not_nonempty_iff_eq_empty.mp h
  have hh := hc.addHaar_frontier volume
  rw [frontier,hk.isClosed.closure_eq,he,diff_empty] at hh
  simp [Measure.real,hh] at hp
end mid

variable {n : ℕ}
lemma productBM (ih : BM (E n)) {A B C : Set (ℝ × E n)}
    (ha : Good A) (hb : Good B) (hc : Good C) (hm : Mix A B C) :
    Real.sqrt (volume.real A * volume.real B) ≤ volume.real C ∧
    (volume.real C ≤ Real.sqrt (volume.real A * volume.real B) →
    ∀ a b, IsGreatest (Prod.fst '' A) a → IsGreatest (Prod.fst '' B) b →
    b-a = (∫ z in B, z.1)/volume.real B - (∫ z in A, z.1)/volume.real A) := by
  obtain ⟨p,pv,pm,ps,pl,pr⟩ := prf ha.1 ha.2.1 ha.2.2
  obtain ⟨q,qv,qm,qs,ql,qr⟩ := prf hb.1 hb.2.1 hb.2.2
  obtain ⟨r,rv,rm,rs,rl,rr⟩ := prf hc.1 hc.2.1 hc.2.2
  have H (x) (hx : x ∈ Prod.fst '' A) (y) (hy : y ∈ Prod.fst '' B) :
      (x+y)/2 ∈ Prod.fst '' C := by
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    exact ⟨_,hm u hu v hv,by simp; ring⟩
  have h := pbm p q r (by
    intro x hx y hy
    have h1 := rl.2 (H _ pl.1 _ ql.1)
    have h2 := rr.2 (H _ pr.1 _ qr.1)
    have ht : (x+y)/2 ∈ Ioo r.l r.r := ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
    refine ⟨ht,?_⟩
    have hp := p.sp x hx
    have hq := q.sp y hy
    have hr := r.sp _ ht
    rw [ps] at hp
    rw [qs] at hq
    rw [rs] at hr
    rw [ps,qs,rs]
    have hmix : Mix (sl A x) (sl B y) (sl C ((x+y)/2)) := by
      intro u hu v hv
      have h := hm (x,u) hu (y,v) hv
      change ((1/2:ℝ)*(x+y),(1/2:ℝ) • (u+v)) ∈ C at h
      rwa [show (1/2:ℝ)*(x+y) = (x+y)/2 by ring] at h
    exact (Real.sqrt_le_iff.mp (ih _ _ _
      (gpos (sk ha.1 _) (sc ha.2.1 _) hp) (gpos (sk hb.1 _) (sc hb.2.1 _) hq)
      (gpos (sk hc.1 _) (sc hc.2.1 _) hr) hmix)).2)
  rw [pv,qv,rv,pm,qm] at h
  refine ⟨h.1,fun hle a b ga gb => ?_⟩
  rw [ga.unique pr,gb.unique qr]
  exact h.2 hle

def splitIso (e : WithLp 2 (ℝ × E n) ≃ₗᵢ[ℝ] E (n+1)) : (ℝ × E n) ≃L[ℝ] E (n+1) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (E n)).symm.trans e.toContinuousLinearEquiv
lemma splitMP (e : WithLp 2 (ℝ × E n) ≃ₗᵢ[ℝ] E (n+1)) :
    MeasurePreserving (splitIso e) volume volume :=
  e.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (E n))

lemma dimIso (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (h : Module.finrank ℝ F = n) : Nonempty (F ≃ₗᵢ[ℝ] E n) := by
  subst n
  exact ⟨(stdOrthonormalBasis ℝ F).repr⟩

lemma allBM (d : ℕ) : BM (E d) := by
  induction d with
  | zero =>
    intro A B C ha hb hc _
    have h (K : Set (E 0)) (hk : Good K) : K = univ :=
      eq_univ_of_forall (fun x => by
        obtain ⟨y,hy⟩ := hk.2.2.mono interior_subset
        rwa [Subsingleton.elim x y])
    rw [h A ha,h B hb,h C hc,← sq,Real.sqrt_sq measureReal_nonneg]
  | succ d ih =>
    obtain ⟨e⟩ := dimIso (WithLp 2 (ℝ × E d)) (n := d+1) (by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × E d)).finrank_eq]
      simp [E,Module.finrank_prod,add_comm])
    intro A B C ha hb hc hm
    have h := (productBM ih (ha.pre (splitIso e)) (hb.pre _) (hc.pre _) (hm.pre _)).1
    unfold Measure.real at *
    rwa [(splitMP e).measure_preimage ha.1.measurableSet.nullMeasurableSet,
      (splitMP e).measure_preimage hb.1.measurableSet.nullMeasurableSet,
      (splitMP e).measure_preimage hc.1.measurableSet.nullMeasurableSet] at h

open scoped InnerProductSpace
abbrev Chart := (ℝ × Plane) ≃L[ℝ] Space
def Axis (v : Space) (R : Chart) := MeasurePreserving R volume volume ∧
  ∀ t y, ⟪v,R (t,y)⟫ = ‖v‖ * t

lemma plane_exists {v : Space} (hv : v ≠ 0) (b : ℝ) :
    ∃ e : Plane →ᵃⁱ[ℝ] Space, range e = {x | ⟪v,x⟫ = b} := by
  let S := (ℝ ∙ v)ᗮ
  obtain ⟨e⟩ := dimIso S (n := 2) (by
    have h := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv] at h
    simp [Space] at h
    exact Nat.add_left_cancel (show 1 + Module.finrank ℝ S = 1+2 from h))
  let p := (b / ⟪v,v⟫) • v
  have hp : ⟪v,p⟫ = b := by rw [inner_smul_right,div_mul_cancel₀ _ (mt inner_self_eq_zero.mp hv)]
  let i := S.subtypeₗᵢ.comp e.symm.toLinearIsometry
  let a := (AffineIsometryEquiv.constVAdd ℝ Space p).toAffineIsometry.comp i.toAffineIsometry
  refine ⟨a,?_⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change ⟪v,p + (e.symm y).val⟫ = b
    rw [inner_add_right,hp,Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (e.symm y).property,add_zero]
  · intro hx
    have h : x-p ∈ S := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [inner_sub_right,hp,show ⟪v,x⟫ = b from hx,sub_self])
    refine ⟨e ⟨_,h⟩,?_⟩
    change p + (e.symm (e ⟨_,h⟩)).val = x
    simp

lemma chart {v : Space} (hv : v ≠ 0) {b : ℝ} {e : Plane →ᵃⁱ[ℝ] Space}
    (he : range e = {x | ⟪v,x⟫ = b}) :
    ∃ R : Chart, Axis v R ∧ ∃ z, ∀ y, e y = R (b/‖v‖,y+z) := by
  let u := ‖v‖⁻¹ • v
  have hp := norm_pos_iff.mpr hv
  have hu : ⟪u,u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne',one_pow]
  have h (y : Plane) : ⟪v,e y⟫ = b := show e y ∈ {x | ⟪v,x⟫ = b} from he ▸ mem_range_self y
  let l := e.linearIsometry
  have hl (y : Plane) : ⟪v,l y⟫ = 0 := by
    have ht := h (y +ᵥ (0:Plane))
    rw [e.map_vadd,vadd_eq_add,inner_add_right,h] at ht
    exact add_right_cancel (ht.trans (zero_add b).symm)
  have ho (y) : ⟪u,l y⟫ = 0 := by rw [real_inner_smul_left,hl,mul_zero]
  let g : WithLp 2 (ℝ × Plane) →ₗ[ℝ] Space :=
    ((LinearMap.fst ℝ ℝ Plane).smulRight u + l.toLinearMap.comp (LinearMap.snd ℝ ℝ Plane)).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × Plane)).toLinearMap
  have hg (x) : ‖g x‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply]
    change ⟪x.ofLp.1 • u + l x.ofLp.2,x.ofLp.1 • u + l x.ofLp.2⟫ = _
    rw [inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,inner_smul_right,
      hu,real_inner_smul_left,ho,inner_smul_right,real_inner_comm u (l _),ho,
      LinearIsometry.inner_map_map]
    simp [sq]
  let i := (show WithLp 2 (ℝ × Plane) →ₗᵢ[ℝ] Space from ⟨g,hg⟩).toLinearIsometryEquiv
    (by rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq]; simp [Plane,Space,Module.finrank_prod])
  let R : Chart := splitIso (n := 2) i
  have eq (t) (y) : ⟪v,R (t,y)⟫ = ‖v‖*t := by
    change ⟪v,t • u + l y⟫ = _
    rw [inner_add_right,hl,inner_smul_right,inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp <;> ring
  obtain ⟨⟨t,z⟩,hz⟩ := R.surjective (e 0)
  have ht : t = b/‖v‖ := by
    rw [eq_div_iff hp.ne',mul_comm,← eq t z,hz,h]
  subst t
  refine ⟨R,⟨splitMP (n := 2) i,eq⟩,z,fun y => ?_⟩
  rw [show (b/‖v‖,y+z) = ((0:ℝ),y) + (b/‖v‖,z) by simp,map_add,hz]
  have hr : R (0,y) = l y := by change (0:ℝ) • u + l y = _; simp
  rw [hr]
  simpa [l] using e.map_vadd (0:Plane) y

variable {k : ℕ}
abbrev B (k : ℕ) := Fin k → ℝ
def L (a b : B k) := ∑ i, a i * b i
def A (m : Fin k → Space) : Space →ₗ[ℝ] B k where
  toFun x i := ⟪m i,x⟫
  map_add' x y := by ext i; simp [inner_add_right]
  map_smul' r x := by ext i; simp [inner_smul_right]
def body (m : Fin k → Space) (b : B k) := {x | A m x ≤ b}
def vol (m : Fin k → Space) (b : B k) := (volume (body m b)).toReal
variable {m : Fin k → Space} {w : B k}
def Areas (m : Fin k → Space) (b a : B k) :=
  ∀ i, ∃ e : Plane →ᵃⁱ[ℝ] Space,
    Set.range e = {x | ⟪m i,x⟫ = b i} ∧
    (volume (e ⁻¹' (body m b ∩ {x | ⟪m i,x⟫ = b i}))).toReal = a i * ‖m i‖
lemma avoid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E →ₗ[ℝ] ℝ) (hf : ∃ x, f x ≠ 0) (b : ℝ) : ∀ᵐ x ∂μ, f x ≠ b := by
  obtain ⟨x,hx⟩ := hf
  let y := (b / f x) • x
  have hy : f y = b := by simp [y,div_mul_cancel₀ _ hx]
  have hk : LinearMap.ker f ≠ ⊤ := by
    intro h; exact hx (LinearMap.mem_ker.mp (by rw [h]; trivial))
  have he : {z | ¬f z ≠ b} = (fun z => z + -y) ⁻¹' (LinearMap.ker f : Set E) := by
    ext z; simp [hy, ← sub_eq_add_neg, sub_eq_zero]
  rw [ae_iff,he,measure_preimage_add_right]
  exact Measure.addHaar_submodule μ _ hk

lemma cut {K : Set (ℝ × Plane)} (hk : IsCompact K) (x : ℝ) :
    volume.real (K ∩ {z | z.1 ≤ x}) = cum (area K) x := by
  have hc := hk.inter_right (isClosed_le continuous_fst (continuous_const (y := x)))
  have h : area (K ∩ {z | z.1 ≤ x}) = (Iic x).indicator (area K) := by
    ext t
    by_cases ht : t ≤ x
    · rw [indicator_of_mem (mem_Iic.mpr ht)]
      simp [area,sl,ht]
    rw [indicator_of_notMem (mt mem_Iic.mp ht)]
    simp [area,sl,ht]
  rw [cum,← integral_indicator measurableSet_Iic,← h]
  simpa using (cav hc (fun _ => 1) continuous_const).2

def Distinct (m : Fin k → Space) :=
  ∀ i j (r : ℝ), 0 < r → m i = r • m j → i = j

lemma nocoin (hm : ∀ i, m i ≠ 0) (hr : Distinct m) {b : B k}
    (hi : ∃ x, ∀ i, A m x i < b i) (i j : Fin k) (hne : j ≠ i)
    {R : Chart} (hR : Axis (m i) R) :
    ∀ᵐ y ∂volume, A m (R (b i / ‖m i‖,y)) j ≠ b j := by
  let t := b i / ‖m i‖
  let f := (LinearMap.proj j).comp ((A m).comp (R.toLinearMap.comp (LinearMap.inr ℝ ℝ Plane)))
  have eq (s : ℝ) (y : Plane) :
      A m (R (s,y)) j = s * A m (R (1,0)) j + f y := by
    rw [show (s,y) = s • ((1:ℝ),(0:Plane)) + (0,y) by simp,map_add,map_smul,map_add,map_smul]
    rfl
  by_cases h : ∃ y, f y ≠ 0
  · filter_upwards [avoid volume f h (b j - t * A m (R (1,0)) j)] with y hy
    rw [eq]; unfold t at hy; exact fun h => hy (by linarith)
  push Not at h
  let r := A m (R (1,0)) j / ‖m i‖
  have hp := norm_pos_iff.mpr (hm i)
  have he (x) : A m x j = r * A m x i := by
    obtain ⟨⟨s,y⟩,rfl⟩ := R.surjective x
    rw [eq,h,add_zero,show A m (R (s,y)) i = _ from hR.2 s y]
    unfold r
    field_simp
  have hn : m j = r • m i := by
    apply ext_inner_right ℝ
    intro x; rw [real_inner_smul_left]; exact he x
  have h0 := le_of_not_gt (fun h => hne (hr j i r h hn))
  obtain ⟨x,hx⟩ := hi
  have hlt : r * b i < b j :=
    (mul_le_mul_of_nonpos_left (hx i).le h0).trans_lt ((he x).symm.trans_lt (hx j))
  exact Eventually.of_forall fun y => by
    rw [he,show A m (R (_,y)) i = _ from hR.2 _ y,mul_div_cancel₀ _ hp.ne']
    exact hlt.ne

lemma coord (hm : ∀ i, m i ≠ 0) (hr : Distinct m) (hk : ∀ b, IsCompact (body m b))
    {b : B k} (hi : ∃ x, ∀ i, A m x i < b i) (i : Fin k)
    {e : Plane →ᵃⁱ[ℝ] Space} (he : range e = {x | ⟪m i,x⟫ = b i}) :
    HasDerivAt (fun t : ℝ => vol m (b + t • Pi.single i 1))
      (volume.real (e ⁻¹' (body m b ∩ {x | ⟪m i,x⟫ = b i})) / ‖m i‖) 0 := by
  obtain ⟨R,hR,z,hz⟩ := chart (hm i) he
  let c := b + Pi.single i 1
  let K := R ⁻¹' body m c
  have hc : IsCompact K := R.toHomeomorph.isCompact_preimage.mpr (hk _)
  let u := fun t : ℝ => (b i + t)/‖m i‖
  have hp := norm_pos_iff.mpr (hm i)
  have cutEq (t : ℝ) (ht : t ≤ 1) :
      R ⁻¹' body m (b + t • Pi.single i 1) = K ∩ {p | p.1 ≤ u t} := by
    ext ⟨s,y⟩
    change (A m (R (s,y)) ≤ b + t • Pi.single i 1) ↔ A m (R (s,y)) ≤ c ∧ s ≤ u t
    have hu : s ≤ u t ↔ A m (R (s,y)) i ≤ b i + t := by
      rw [show A m (R (s,y)) i = _ from hR.2 s y,mul_comm]; exact le_div_iff₀ hp
    rw [hu]
    constructor
    · intro H
      refine ⟨H.trans (fun j => ?_), by simpa using H i⟩
      by_cases hj : j = i
      · subst j; simpa [c]
      simp [c,Pi.single_eq_of_ne hj]
    rintro ⟨H,h⟩ j
    by_cases hj : j = i
    · subst j; simpa
    simpa [c,Pi.single_eq_of_ne hj] using H j
  have ha : ContinuousAt (area K) (u 0) := by
    refine (ENNReal.tendsto_toReal ((sk hc _).measure_lt_top (μ := volume)).ne).comp
      (show Tendsto (fun s => volume (sl K s)) (𝓝 (u 0)) (𝓝 (volume (sl K (u 0)))) from ?_)
    apply tendsto_measure_of_ae_tendsto_indicator _ (sk hc _).measurableSet
      (fun d => (sk hc d).measurableSet) (hc.image continuous_snd).measurableSet
      (hc.image continuous_snd).measure_lt_top.ne
    · exact Eventually.of_forall fun d y hy => ⟨(d,y),hy,rfl⟩
    have h : ∀ᵐ y ∂volume, ∀ j, A m (R (u 0,y)) j ≠ c j := by
      rw [ae_all_iff]
      intro j
      by_cases hj : j = i
      · subst j
        exact Eventually.of_forall fun y => by
          rw [show A m (R (_,y)) i = _ from hR.2 _ y]
          simp [u,c,mul_div_cancel₀ _ hp.ne']
      simpa [c,u,Pi.single_eq_of_ne hj] using nocoin hm hr hi i j hj hR
    filter_upwards [h] with y hy
    have h' : ∀ᶠ s in 𝓝 (u 0), ∀ j, A m (R (s,y)) j ≤ c j ↔ A m (R (u 0,y)) j ≤ c j := by
      rw [eventually_all]
      intro j
      have cont : Continuous (fun s : ℝ => A m (R (s,y)) j) :=
        (continuous_apply _).comp ((A m).continuous_of_finiteDimensional.comp
          (R.continuous.comp (continuous_id.prodMk continuous_const)))
      rcases lt_or_gt_of_ne (hy j) with h|h
      · filter_upwards [cont.continuousAt.eventually (gt_mem_nhds h)] with s hs
        exact iff_of_true (le_of_lt hs) h.le
      filter_upwards [cont.continuousAt.eventually (lt_mem_nhds h)] with s hs
      exact iff_of_false (not_le_of_gt hs) (not_le_of_gt h)
    exact h'.mono fun s hs => forall_congr' hs
  have hv : (fun t : ℝ => vol m (b + t • Pi.single i 1)) =ᶠ[𝓝 0] cum (area K) ∘ u := by
    filter_upwards [gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with t ht
    rw [Function.comp_apply,← cut hc,← cutEq t (le_of_lt ht),Measure.real,
      hR.1.measure_preimage (hk _).measurableSet.nullMeasurableSet]; rfl
  have heq : e ⁻¹' (body m b ∩ {x | ⟪m i,x⟫ = b i}) = (fun y => y+z) ⁻¹' sl K (u 0) := by
    have ce := cutEq 0 zero_le_one
    simp only [zero_smul,add_zero] at ce
    ext y
    have hy : e y ∈ {x | ⟪m i,x⟫ = b i} := he ▸ mem_range_self y
    simp only [mem_preimage,mem_inter_iff,hy,and_true,hz]
    have := Set.ext_iff.mp ce (u 0,y+z)
    simpa [sl,u,hR.2,mul_div_cancel₀ _ hp.ne'] using this
  have H := (cder (f := area K) (by simpa using (cav hc (fun _ => 1) continuous_const).1)).2 _ ha
  rw [heq,Measure.real,measure_preimage_add_right]
  simpa [area,Measure.real,div_eq_mul_inv] using!
    (H.comp 0 (((hasDerivAt_id' (0:ℝ)).const_add (b i)).div_const ‖m i‖)).congr_of_eventuallyEq hv

def LogBound (V : B k → ℝ) : Prop :=
  ∀ b c, 0 < V b → 0 < V c →
    0 < V ((1/2:ℝ) • (b+c)) ∧
    Real.log (V b) + Real.log (V c) ≤ 2 * Real.log (V ((1/2:ℝ) • (b+c)))

lemma squeezed {f g h : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) (hh : HasDerivAt h a 0)
    (e : f 0 = g 0) (e' : h 0 = g 0) (hl : ∀ᶠ t in 𝓝 0, f t ≤ g t ∧ g t ≤ h t) :
    HasDerivAt g a 0 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right] at *
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh.1 hf.1
    all_goals
      filter_upwards [self_mem_nhdsWithin,hl.filter_mono nhdsWithin_le_nhds] with t ht hu
      simp only [slope_def_field,sub_zero,e,e']
      apply div_le_div_of_nonpos_of_le (le_of_lt (show t < 0 from ht))
      linarith [hu.1,hu.2]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.2 hh.2
  all_goals
    filter_upwards [self_mem_nhdsWithin,hl.filter_mono nhdsWithin_le_nhds] with t ht hu
    simp only [slope_def_field,sub_zero,e,e']
    apply div_le_div_of_nonneg_right _ (le_of_lt (show 0 < t from ht))
    linarith [hu.1,hu.2]

def line (F : B k → ℝ) (b d : B k) (t : ℝ) := F (b + t • d)
lemma rescale {F : B k → ℝ} {b d : B k} {a : ℝ}
    (h : HasDerivAt (line F b d) a 0) (r : ℝ) :
    HasDerivAt (fun t => line F b d (t*r)) (a*r) 0 :=
  by simpa using! (show HasDerivAt (line F b d) a (0*r) by simpa).comp 0 ((hasDerivAt_id' 0).mul_const r)

lemma combine {V : B k → ℝ} (hl : LogBound V) (hc : Continuous V) {b d e : B k}
    (hp : 0 < V b) {a z : ℝ}
    (hd : HasDerivAt (line (Real.log ∘ V) b d) a 0)
    (he : HasDerivAt (line (Real.log ∘ V) b e) z 0) :
    HasDerivAt (line (Real.log ∘ V) b (d+e)) (a+z) 0 := by
  have pos (u : B k) (r : ℝ) : ∀ᶠ t : ℝ in 𝓝 0, 0 < V (b + (t*r) • u) :=
    (show Continuous (fun t : ℝ => V (b + (t*r) • u)) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa))
  have h1 := ((rescale hd 2).add (rescale he 2)).div_const 2
  have h2 := ((rescale hd (1/2)).const_mul 2).sub (rescale he (-1))
  rw [show (a*2+z*2)/2 = a+z by ring] at h1
  rw [show 2*(a*(1/2))-z*(-1) = a+z by ring] at h2
  refine squeezed h1 h2 (by simp [line] <;> ring) (by simp [line] <;> ring) ?_
  filter_upwards [pos d 2,pos e 2,pos (d+e) 1,pos e (-1)] with t hD hE hS hN
  rw [mul_one] at hS
  have lo := (hl _ _ hD hE).2
  have up := (hl _ _ hS hN).2
  rw [show (1/2:ℝ) • (b+(t*2) • d+(b+(t*2) • e)) = b+t • (d+e) by module] at lo
  rw [show (1/2:ℝ) • (b+t • (d+e)+(b+(t*(-1)) • e)) = b+(t*(1/2)) • d by module] at up
  simp only [line,Function.comp_apply,Pi.add_apply,Pi.sub_apply]
  constructor <;> linarith

lemma total {V : B k → ℝ} (hl : LogBound V) (hc : Continuous V) {b a : B k}
    (hp : 0 < V b) (hd : ∀ i, HasDerivAt (line V b (Pi.single i 1)) (a i) 0) (d : B k) :
    HasDerivAt (line V b d) (L a d) 0 := by
  have H (s : Finset (Fin k)) :
      HasDerivAt (line (Real.log ∘ V) b (∑ i ∈ s, d i • Pi.single i 1))
        (∑ i ∈ s, a i / V b * d i) 0 := by
    induction s using Finset.induction_on with
    | empty => unfold line; simpa [line] using (hasDerivAt_const (0:ℝ) (Real.log (V b)))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      refine combine hl hc hp ?_ ih
      have h := (hd i).log (by simp [line,hp.ne'])
      unfold line
      simpa [line,smul_smul] using! rescale (F := Real.log ∘ V) (b := b)
        (d := Pi.single i 1) h (d i)
  have he : (∑ i, d i • (Pi.single i 1 : B k)) = d := by
    ext j; simp [Finset.sum_apply,Pi.single_apply,ite_mul]
  have h := (H Finset.univ).exp
  rw [he] at h
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), 0 < V (b + t • d) :=
    (show Continuous (line V b d) by unfold line; fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa [line]))
  convert h.congr_of_eventuallyEq (f₁ := line V b d)
    (hh.mono fun t ht => (Real.exp_log ht).symm) using 1
  all_goals try rfl
  simp only [line,zero_smul,add_zero,Function.comp_apply,Real.exp_log hp,L,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

lemma Lscale (a b : B k) (t : ℝ) : L a (t • b) = t * L a b := by
  simp [L, Finset.mul_sum, mul_left_comm]
lemma Ladd (a b c : B k) : L a (b+c) = L a b + L a c := by
  simp [L,mul_add,Finset.sum_add_distrib]
lemma Lsub (a b c : B k) : L a (b-c) = L a b - L a c := by
  simp [L,mul_sub,Finset.sum_sub_distrib]

def Critical (V : B k → ℝ) (w b : B k) : Prop :=
  0 < V b ∧ L w b = 3 * V b ∧
    ∀ d : B k, HasDerivAt (fun t : ℝ => V (b + t • d)) (L w d) 0

lemma maximal {V : B k → ℝ} {w b c : B k}
    (hl : LogBound V) (hb : Critical V w b) (he : L w c = L w b) :
    V c ≤ V b := by
  by_cases hc : 0 < V c
  · have h := (hb.2.2 (c-b)).log (by simpa using hb.1.ne')
    rw [Lsub,he,sub_self,zero_div] at h
    let r := (1/2:ℝ)
    have hr : 0 < r := by norm_num [r]
    have H (n : ℕ) : 0 < V (b + r^n • (c-b)) ∧
        r^n * (Real.log (V c) - Real.log (V b)) ≤
        Real.log (V (b + r^n • (c-b))) - Real.log (V b) := by
      induction n with
      | zero => simpa [add_comm] using hc
      | succ n ih =>
        have hmid := hl _ _ hb.1 ih.1
        rw [show (1/2:ℝ) • (b+(b+r^n • (c-b))) = b+r^(n+1) • (c-b) by
          rw [pow_succ]; unfold r; module] at hmid
        refine ⟨hmid.1,?_⟩
        rw [pow_succ] at hmid ⊢
        unfold r at *
        linarith [ih.2,hmid.2]
    have ht : Tendsto (fun n : ℕ => r^n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le (by norm_num [r])),
        (Eventually.of_forall fun n => pow_pos hr n)⟩
    have lim : Real.log (V c) - Real.log (V b) ≤ 0 := by
      apply ge_of_tendsto (((hasDerivAt_iff_tendsto_slope_left_right.mp h).2).comp ht)
      apply Eventually.of_forall
      intro n
      simp only [Function.comp_apply,slope_def_field,zero_smul,add_zero,sub_zero]
      rw [le_div_iff₀ (pow_pos hr n),mul_comm]
      exact (H n).2
    exact (Real.log_le_log_iff hc hb.1).mp (sub_nonpos.mp lim)
  exact (le_of_not_gt hc).trans hb.1.le

lemma vol_pos {b : B k} (hk : IsCompact (body m b)) (h : (interior (body m b)).Nonempty) :
    0 < vol m b := by
  apply ENNReal.toReal_pos _ hk.measure_lt_top.ne
  exact ne_of_gt ((isOpen_interior.measure_pos volume h).trans_le (measure_mono interior_subset))

lemma good_body (hk : ∀ b, IsCompact (body m b)) {b : B k} (h : 0 < vol m b) :
    Good (body m b) := by
  refine gpos (hk b) ?_ h
  intro x hx y hy a c ha hc he
  change A m (a • x + c • y) ≤ b
  rw [map_add,map_smul,map_smul]
  intro i
  change a * A m x i + c * A m y i ≤ b i
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
    (mul_le_mul_of_nonneg_left (hy i) hc)).trans_eq (by rw [← add_mul,he,one_mul])

lemma mixing (b c : B k) : Mix (body m b) (body m c) (body m ((1/2:ℝ) • (b+c))) := by
  intro x hx y hy
  change A m _ ≤ _
  rw [map_smul,map_add]
  exact fun i => mul_le_mul_of_nonneg_left (add_le_add (hx i) (hy i)) (by norm_num : (0:ℝ) ≤ 1/2)

lemma logbound (hk : ∀ b, IsCompact (body m b)) : LogBound (vol m) := by
  intro b c hb hc
  have ha := good_body hk hb
  have hd := good_body hk hc
  obtain ⟨x,hx⟩ := ha.2.2
  obtain ⟨y,hy⟩ := hd.2.2
  have hi : (1/2:ℝ) • (x+y) ∈ interior (body m ((1/2:ℝ) • (b+c))) := by
    rw [mem_interior_iff_mem_nhds]
    have h : Continuous (fun z : Space => (2:ℝ) • z - y) := by fun_prop
    have H := h.continuousAt (x := (1/2:ℝ) • (x+y))
    filter_upwards [H.eventually (mem_interior_iff_mem_nhds.mp
      (show (2:ℝ) • ((1/2:ℝ) • (x+y))-y ∈ interior (body m b) by
        rw [show (2:ℝ) • ((1/2:ℝ) • (x+y))-y = x by module]; exact hx))] with z hz
    simpa only [sub_add_cancel,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] using
      mixing b c _ hz y (interior_subset hy)
  have hp := vol_pos (hk _) ⟨_,hi⟩
  have h := allBM 3 _ _ _ ha hd (good_body hk hp) (mixing b c)
  have h' := (Real.sqrt_le_iff.mp h).2
  have z := Real.log_le_log (mul_pos hb hc) (show vol m b * vol m c ≤ _ from h')
  rw [Real.log_mul hb.ne' hc.ne',Real.log_pow] at z
  exact ⟨hp,by simpa using! z⟩

def center (S : Set Space) := (volume.real S)⁻¹ • ∫ x in S, x

lemma rigid (hm : ∀ i, m i ≠ 0) (hk : ∀ b, IsCompact (body m b))
    {b c : B k} (hb : 0 < vol m b) (hv : vol m b = vol m c)
    (hle : vol m ((1/2:ℝ) • (b+c)) ≤ vol m b) :
    ∃ t : Space, body m c = (fun x => t + x) '' body m b := by
  have hc : 0 < vol m c := hv ▸ hb
  have ha := good_body hk hb
  have hd := good_body hk hc
  have he := good_body hk ((logbound hk b c hb hc).1)
  let t := center (body m c) - center (body m b)
  have H (i) : ∃ a d, IsGreatest ((fun x => ⟪m i,x⟫) '' body m b) a ∧
      IsGreatest ((fun x => ⟪m i,x⟫) '' body m c) d ∧ d - a = ⟪m i,t⟫ := by
    obtain ⟨e,heq⟩ := plane_exists (hm i) 0
    obtain ⟨R,hR,_⟩ := chart (hm i) heq
    have hh := (productBM (allBM 2) (ha.pre R) (hd.pre R) (he.pre R)
      ((mixing b c).pre R)).2
    have eq (b : B k) : volume.real (R ⁻¹' body m b) = vol m b :=
      congrArg ENNReal.toReal (hR.1.measure_preimage (hk b).measurableSet.nullMeasurableSet)
    simp only [eq,← hv,← sq,Real.sqrt_sq hb.le] at hh
    have aux (b : B k) (hg : Good (body m b)) :
        ∃ a, IsGreatest (Prod.fst '' (R ⁻¹' body m b)) a ∧
          IsGreatest ((fun x => ⟪m i,x⟫) '' body m b) (‖m i‖*a) := by
      have g := hg.pre R
      obtain ⟨a,ga⟩ := (g.1.image continuous_fst).exists_isGreatest
        ((g.2.2.mono interior_subset).image _)
      refine ⟨a,ga,?_,?_⟩
      · obtain ⟨⟨s,y⟩,h,rfl⟩ := ga.1
        exact ⟨_,h,hR.2 s y⟩
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨⟨s,y⟩,rfl⟩ := R.surjective x
      change ⟪m i,R (s,y)⟫ ≤ _
      rw [hR.2]
      exact mul_le_mul_of_nonneg_left (ga.2 ⟨(s,y),hx,rfl⟩) (norm_nonneg _)
    obtain ⟨a,ga,fa⟩ := aux b ha
    obtain ⟨d,gd,fd⟩ := aux c hd
    refine ⟨_,_,fa,fd,?_⟩
    have mom (b : B k) : ⟪m i,center (body m b)⟫ =
        ‖m i‖ * ((∫ z in R ⁻¹' body m b, z.1)/vol m b) := by
      have hi : IntegrableOn (fun x : Space => x) (body m b) :=
        continuous_id.continuousOn.integrableOn_compact (hk b)
      rw [center,inner_smul_right,← integral_inner hi,
        ← hR.1.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding]
      simp_rw [hR.2,integral_const_mul]
      change (vol m b)⁻¹ * _ = _
      ring
    unfold t
    rw [← mul_sub,hh hle a d ga gd,inner_sub_right,mom,mom,hv]
    <;> ring
  refine ⟨t,?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨x-t,fun i => ?_,by abel⟩
    obtain ⟨a,d,ga,gd,eq⟩ := H i
    obtain ⟨y,hy,rfl⟩ := ga.1
    change ⟪m i,x-t⟫ ≤ b i
    rw [inner_sub_right]
    linarith [gd.2 (mem_image_of_mem _ hx),show ⟪m i,y⟫ ≤ b i from hy i]
  rintro ⟨y,hy,rfl⟩ i
  obtain ⟨a,d,ga,gd,eq⟩ := H i
  obtain ⟨x,hx,rfl⟩ := gd.1
  change ⟪m i,t+y⟫ ≤ c i
  rw [inner_add_right]
  linarith [ga.2 (mem_image_of_mem _ hy),show ⟪m i,x⟫ ≤ c i from hx i]

lemma dot (x y : Space) :
    ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma frame (a b c : Space) (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1)
    (hc : ⟪c,c⟫ = 1) (hab : ⟪a,b⟫ = 0) (hac : ⟪a,c⟫ = 0)
    (hbc : ⟪b,c⟫ = 0) : a 0 ^ 2 + b 0 ^ 2 + c 0 ^ 2 = 1 := by
  let f : Fin 3 → Space := ![a,b,c]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => f i j
  have h : M * M.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, M, Matrix.of_apply, ← dot]
    fin_cases i <;> fin_cases j <;> simp [f] <;>
      first | simpa using ha | simpa using hb | simpa using hc | assumption | rw [real_inner_comm]; assumption
  have z := congrArg (fun N : Matrix (Fin 3) (Fin 3) ℝ => N 0 0)
    (mul_eq_one_comm.mp h)
  simpa [Matrix.mul_apply, Fin.sum_univ_three, M, f, sq] using z

def J : Space →ₗ[ℝ] Space where
  toFun x := WithLp.toLp 2 ![-x 0,x 1,x 2]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp

lemma dual (x y : Space) : ⟪J x,y⟫ = lorentz x y := by
  simp [dot,J,lorentz]

lemma invol (x : Space) : J (J x) = x := by
  ext i; fin_cases i <;> simp [J]

lemma unit_ne {n : Space} (h : lorentz n n = 1 ∨ lorentz n n = -1) : n ≠ 0 := by
  rintro rfl
  norm_num [lorentz] at h

lemma normJ (x : Space) : ‖J x‖ = ‖x‖ := by
  have h : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, dot, dot]
    simp [J]
  nlinarith [norm_nonneg x, norm_nonneg (J x)]

lemma tangent {n : Space} {b : ℝ} {e : Plane →ᵃⁱ[ℝ] Space}
    (he : Set.range e = supportingPlane n b) (x : Plane) :
    ⟪e.linearIsometry x, J n⟫ = 0 := by
  have h (y : Plane) : ⟪J n, e y⟫ = b := by
    rw [dual]; exact (show e y ∈ supportingPlane n b from he ▸ Set.mem_range_self y)
  have hx := h (x +ᵥ (0 : Plane))
  rw [e.map_vadd, vadd_eq_add, inner_add_right, h] at hx
  rw [real_inner_comm]; linarith

lemma metric (x y : Space) : lorentz x y = ⟪x,y⟫ - 2*x 0*y 0 := by
  rw [dot,lorentz]; ring

lemma density {n : Space} {b : ℝ} {e : Plane →ᵃⁱ[ℝ] Space}
    (hn : lorentz n n = 1 ∨ lorentz n n = -1)
    (he : Set.range e = supportingPlane n b) (F : Set Space) :
    facetArea e F = (volume (e ⁻¹' F)).toReal / ‖n‖ := by
  let u := e.linearIsometry (EuclideanSpace.single (0 : Fin 2) 1)
  let v := e.linearIsometry (EuclideanSpace.single (1 : Fin 2) 1)
  have hu : ⟪u,u⟫ = 1 := by rw [LinearIsometry.inner_map_map]; simp
  have hv : ⟪v,v⟫ = 1 := by rw [LinearIsometry.inner_map_map]; simp
  have huv : ⟪u,v⟫ = 0 := by rw [LinearIsometry.inner_map_map, EuclideanSpace.inner_single_left]; simp
  have hp := norm_pos_iff.mpr (unit_ne hn)
  have hc : ⟪‖n‖⁻¹ • J n, ‖n‖⁻¹ • J n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, normJ, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne', one_pow]
  have h := frame u v _ hu hv hc huv
    (by rw [inner_smul_right, tangent he, mul_zero])
    (by rw [inner_smul_right, tangent he, mul_zero])
  have hj : (‖n‖⁻¹ • J n) 0 = -n 0 / ‖n‖ := by simp [J,div_eq_mul_inv,mul_comm]
  rw [hj] at h
  have hd : lorentz u u * lorentz v v - lorentz u v ^ 2 =
      -(lorentz n n) / ‖n‖ ^ 2 := by
    rw [metric,metric,metric,metric,hu,hv,huv,real_inner_self_eq_norm_sq]
    field_simp at h ⊢
    linarith
  change _ * Real.sqrt |lorentz u u * lorentz v v - lorentz u v ^ 2| = _
  rw [hd,abs_div,abs_neg,abs_of_pos (pow_pos hp 2),Real.sqrt_div (abs_nonneg _),
    Real.sqrt_sq hp.le]
  rcases hn with h1|h1 <;> simp [h1,div_eq_mul_inv]

lemma cost_zero (hz : ∑ i, w i • m i = 0) (x : Space) : L w (A m x) = 0 := by
  simpa [sum_inner, real_inner_smul_left, L, A] using
    congrArg (fun y : Space => ⟪y,x⟫) hz

lemma compact_body (hs : Submodule.span ℝ (Set.range m) = ⊤)
    (hw : ∀ i, 0 < w i) (hz : ∑ i, w i • m i = 0) (b : B k) :
    IsCompact (body m b) := by
  have hi : Function.Injective (A m) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    have h : ∀ y ∈ Submodule.span ℝ (Set.range m), ⟪y,x⟫ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨i,rfl⟩ := hy; exact congrFun hx i
      | zero => simp
      | add u v _ _ hu hv => rw [inner_add_left,hu,hv,add_zero]
      | smul a u _ hu => rw [real_inner_smul_left,hu,mul_zero]
    exact inner_self_eq_zero.mp (h x (by rw [hs]; trivial))
  have he := (A m).isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let l : B k := fun i => b i - L w b / w i
  have eq : body m b = (A m) ⁻¹' Set.Icc l b := by
    ext x
    refine ⟨fun hx => ⟨fun i => ?_, hx⟩,fun h => h.2⟩
    change b i - L w b / w i ≤ A m x i
    rw [sub_le_comm, le_div_iff₀ (hw i),mul_comm]
    have h : L w (b - A m x) = L w b := by rw [Lsub,cost_zero hz,sub_zero]
    exact (Finset.single_le_sum (f := fun j => w j * (b - A m x) j)
      (fun j _ => mul_nonneg (hw j).le (sub_nonneg.mpr (hx j)))
      (Finset.mem_univ i)).trans_eq h
  rw [eq]
  exact he.isCompact_preimage isCompact_Icc

open scoped Pointwise in
lemma vol_scale (m : Fin k → Space) (b : B k) (t : ℝ) (ht : 0 < t) :
    vol m (t • b) = t^3 * vol m b := by
  have h : body m (t • b) = t • body m b := by
    ext x
    constructor
    · intro hx
      refine ⟨t⁻¹ • x,?_,smul_inv_smul₀ ht.ne' x⟩
      change A m (t⁻¹ • x) ≤ b
      rw [map_smul]
      exact fun i => (inv_mul_le_iff₀ ht).mpr (hx i)
    · rintro ⟨y,hy,rfl⟩
      change A m (t • y) ≤ t • b
      rw [map_smul]
      exact fun i => mul_le_mul_of_nonneg_left (hy i) ht.le
  unfold vol
  rw [h,Measure.addHaar_smul_of_nonneg volume ht.le]
  simp [Space, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]

lemma regular (hm : ∀ i, m i ≠ 0) (b : B k) :
    ∀ᵐ x ∂volume, ∀ i, A m x i ≠ b i := by
  rw [ae_all_iff]
  intro i
  exact avoid volume ((LinearMap.proj i).comp (A m))
    ⟨m i,show ⟪m i,m i⟫ ≠ 0 from mt inner_self_eq_zero.mp (hm i)⟩ (b i)

lemma cont_vol (hm : ∀ i, m i ≠ 0) (hk : ∀ b, IsCompact (body m b)) :
    Continuous (vol m) := by
  rw [continuous_iff_continuousAt]
  intro b
  let c : B k := fun i => b i + 1
  refine (ENNReal.tendsto_toReal ((hk b).measure_lt_top (μ := volume)).ne).comp
    (show Tendsto (fun d => volume (body m d)) (𝓝 b) (𝓝 (volume (body m b))) from ?_)
  apply tendsto_measure_of_ae_tendsto_indicator (𝓝 b) (hk b).measurableSet
    (fun d => (hk d).measurableSet) (hk c).measurableSet (hk c).measure_lt_top.ne
  · have h : ∀ᶠ d in 𝓝 b, ∀ i, d i < c i := by
      rw [eventually_all]
      intro i
      exact (continuous_apply i).continuousAt.eventually (gt_mem_nhds (by simp [c]))
    exact h.mono fun d hd x hx => le_trans hx (show d ≤ c from fun i => (hd i).le)
  · filter_upwards [regular hm b] with x hx
    have h : ∀ᶠ d in 𝓝 b, ∀ i, A m x i ≤ d i ↔ A m x i ≤ b i := by
      rw [eventually_all]
      intro i
      rcases lt_or_gt_of_ne (hx i) with h|h
      · filter_upwards [(continuous_apply i).continuousAt.eventually (lt_mem_nhds h)]
          with d hd using iff_of_true (le_of_lt hd) h.le
      · filter_upwards [(continuous_apply i).continuousAt.eventually (gt_mem_nhds h)]
          with d hd using iff_of_false (not_le_of_gt hd) (not_le_of_gt h)
    exact h.mono fun d hd => forall_congr' hd

lemma strict_pt (hm : ∀ i, m i ≠ 0) {b : B k} (h : 0 < vol m b) :
    ∃ x, ∀ i, A m x i < b i := by
  by_contra! hno
  have hn : volume (body m b) = 0 := by
    refine measure_mono_null (t := {x | ¬ ∀ i, A m x i ≠ b i}) ?_ (ae_iff.mp (regular hm b))
    intro x hx hr
    obtain ⟨i,hi⟩ := hno x
    exact hr i (le_antisymm (hx i) hi)
  simp [vol,hn] at h

lemma interior_pt {b : B k} {x : Space} (hx : ∀ i, A m x i < b i) :
    x ∈ interior (body m b) := by
  rw [mem_interior_iff_mem_nhds]
  have h : ∀ᶠ y in 𝓝 x, ∀ i, A m y i < b i := by
    rw [eventually_all]
    exact fun i => ((continuous_apply i).comp (A m).continuous_of_finiteDimensional).continuousAt.eventually
      (gt_mem_nhds (hx i))
  exact h.mono fun y hy i => (hy i).le

lemma shift_body [Nonempty (Fin k)] (hm : ∀ i, m i ≠ 0) (hw : ∀ i, 0 < w i)
    (hz : ∑ i, w i • m i = 0) (b : B k) (hb : 0 < vol m b) :
    ∃ c, 0 ≤ c ∧ L w c = L w b ∧ vol m c = vol m b ∧ 0 < L w b := by
  obtain ⟨x,hx⟩ := strict_pt hm hb
  have he : L w (b - A m x) = L w b := by rw [Lsub,cost_zero hz,sub_zero]
  refine ⟨b - A m x,fun i => (sub_pos.mpr (hx i)).le,he,?_,?_⟩
  · have eq : body m (b - A m x) = (fun y => y + x) ⁻¹' body m b := by
      ext y
      change A m y ≤ b - A m x ↔ A m (y + x) ≤ b
      rw [map_add,le_sub_iff_add_le]
    rw [vol,eq,measure_preimage_add_right]; rfl
  · rw [← he]
    exact Finset.sum_pos (fun i _ => mul_pos (hw i) (sub_pos.mpr (hx i))) Finset.univ_nonempty

lemma maximize (V : B k → ℝ) (w : B k) (hw : ∀ i, 0 < w i)
    (hc : Continuous V) (hs : ∀ b (t : ℝ), 0 < t → V (t • b) = t^3 * V b)
    (hp : ∃ b, 0 < V b)
    (ht : ∀ b, 0 < V b → ∃ c, 0 ≤ c ∧ L w c = L w b ∧ V c = V b ∧ 0 < L w b) :
    ∃ b, 0 < V b ∧ L w b = 1 ∧ ∀ c, L w c = 1 → V c ≤ V b := by
  let S := Set.Icc (0 : B k) (fun i => (w i)⁻¹) ∩ {b | L w b = 1}
  have compact : IsCompact S := by
    refine isCompact_Icc.inter_right (isClosed_eq ?_ continuous_const)
    unfold L
    fun_prop
  have shift (b : B k) (hb : 0 < V b) (he : L w b = 1) :
      ∃ c ∈ S, V c = V b := by
    obtain ⟨c,hc0,hcw,hcv,_⟩ := ht b hb
    rw [he] at hcw
    refine ⟨c,⟨⟨hc0,fun i => ?_⟩,hcw⟩,hcv⟩
    change c i ≤ (w i)⁻¹
    rw [← one_div, le_div_iff₀ (hw i), mul_comm, ← hcw]
    exact Finset.single_le_sum (f := fun j => w j * c j)
      (fun j _ => mul_nonneg (hw j).le (hc0 j)) (Finset.mem_univ i)
  obtain ⟨a,ha⟩ := hp
  obtain ⟨_,_,_,_,hw0⟩ := ht a ha
  have hv : 0 < V ((L w a)⁻¹ • a) := by
    rw [hs _ _ (by positivity)]; positivity
  obtain ⟨d,hd,hdv⟩ := shift _ hv (by rw [Lscale, inv_mul_cancel₀ hw0.ne'])
  obtain ⟨b,hb,hmax⟩ := compact.exists_isMaxOn ⟨d,hd⟩ hc.continuousOn
  have hbv : 0 < V b := (hdv.symm ▸ hv : 0 < V d).trans_le (hmax hd)
  refine ⟨b,hbv,hb.2,fun c hcw => ?_⟩
  by_cases h : 0 < V c
  · obtain ⟨x,hx,hxv⟩ := shift c h hcw
    exact hxv ▸ (show V x ≤ V b from hmax hx)
  exact (le_of_not_gt h).trans hbv.le

lemma euler {b a : B k}
    (h : ∀ d : B k, HasDerivAt (fun t : ℝ => vol m (b + t • d)) (L a d) 0) :
    L a b = 3 * vol m b := by
  have hh := ((((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 3).mul_const (vol m b))
  have he : (fun t : ℝ => vol m (b + t • b)) =ᶠ[𝓝 0]
      (fun t => (1+t)^3 * vol m b) := by
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
    simpa [add_smul] using vol_scale m b (1+t) (by linarith)
  simpa using (h b).unique (hh.congr_of_eventuallyEq he)

lemma stationary (V : B k → ℝ) (w : B k)
    (hs : ∀ b (t : ℝ), 0 < t → V (t • b) = t^3 * V b)
    (hm : ∃ b, 0 < V b ∧ L w b = 1 ∧ ∀ c, L w c = 1 → V c ≤ V b)
    (hd : ∀ b, 0 < V b → ∃ a : B k, L a b = 3 * V b ∧
      ∀ d : B k, HasDerivAt (fun t : ℝ => V (b + t • d)) (L a d) 0) :
    ∃ b, Critical V w b := by
  obtain ⟨x,hx,h1,hmax⟩ := hm
  let r := (Real.sqrt (3 * V x))⁻¹
  have hr : 0 < r := by unfold r; positivity
  let b := r • x
  have hb : 0 < V b := by unfold b; rw [hs _ _ hr]; positivity
  have he : L w b = r := by rw [Lscale,h1,mul_one]
  have hv : r = 3 * V b := by
    change r = 3 * V (r • x)
    rw [hs _ _ hr]
    have hr2 : r^2 * (3 * V x) = 1 := by
      unfold r
      rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
    linear_combination -r * hr2
  obtain ⟨a,ha,had⟩ := hd b hb
  refine ⟨b,hb,he.trans hv,fun d => ?_⟩
  let u := d - (L w d / r) • b
  have hu : L w u = 0 := by
    rw [Lsub,Lscale,he,div_mul_cancel₀ _ hr.ne',sub_self]
  have loc : IsLocalMax (fun t : ℝ => V (b + t • u)) 0 := by
    apply Eventually.of_forall
    intro t
    change V (b + t • u) ≤ V (b + (0:ℝ) • u)
    rw [zero_smul,add_zero]
    have h := hmax (r⁻¹ • (b + t • u)) (by
      rw [Lscale,Ladd,he,Lscale,hu,mul_zero,add_zero,inv_mul_cancel₀ hr.ne'])
    rw [hs _ _ (inv_pos.mpr hr)] at h
    calc
      _ = r^3 * (r⁻¹ ^ 3 * V (b + t • u)) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
      _ ≤ r^3 * V x := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := (hs x r hr).symm
  have hz := loc.hasDerivAt_eq_zero (had u)
  rw [Lsub,Lscale,ha,← hv,div_mul_cancel₀ _ hr.ne',sub_eq_zero] at hz
  rw [← hz]
  exact had d

lemma vol_le {V : B k → ℝ} {w b c : B k}
    (hl : LogBound V) (hs : ∀ b (t : ℝ), 0 < t → V (t • b) = t^3 * V b)
    (hb : Critical V w b) (hc : Critical V w c) : V b ≤ V c := by
  by_contra! h
  let t := V b / V c
  have ht : 1 < t := (one_lt_div hc.1).mpr h
  have he : L w (t • c) = L w b := by
    rw [Lscale,hc.2.1,hb.2.1,mul_left_comm,show t * V c = V b from div_mul_cancel₀ _ hc.1.ne']
  have hu := maximal hl hb he
  rw [hs _ _ (by linarith)] at hu
  have htc : t * V c = V b := div_mul_cancel₀ _ hc.1.ne'
  have h3 : t < t^3 := by
    calc
      t = t^1 := by ring
      _ < t^3 := pow_lt_pow_right₀ ht (by decide)
  linarith [mul_lt_mul_of_pos_right h3 hc.1]

lemma equiv_real (n : Fin k → Space) (hn : ∀ i, lorentz (n i) (n i) = 1 ∨ lorentz (n i) (n i) = -1)
    (P : Set Space) :
    Realizes n w P ↔ IsCompact P ∧ (interior P).Nonempty ∧
      ∃ b, P = body (J ∘ n) b ∧ Areas (J ∘ n) b w := by
  have he (b : B k) : (⋂ i, {x | lorentz (n i) x ≤ b i}) = body (J ∘ n) b := by
    ext x; simp [body,A,dual,Pi.le_def]
  simp only [Realizes,he,Areas,Function.comp_apply,dual,normJ,supportingPlane]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun b =>
    and_congr_right fun hb => forall_congr' fun i => exists_congr fun e =>
    and_congr_right fun he => ?_
  rw [hb,density (hn i) (show Set.range e = supportingPlane (n i) (b i) from he),
    div_eq_iff (norm_pos_iff.mpr (unit_ne (hn i))).ne']

lemma finish [Nonempty (Fin k)] (hm : ∀ i, m i ≠ 0) (hr : Distinct m)
    (hs : Submodule.span ℝ (Set.range m) = ⊤)
    (hw : ∀ i, 0 < w i) (hz : ∑ i, w i • m i = 0) :
    ∃ b, Good (body m b) ∧ Areas m b w ∧ ∀ c, 0 < vol m c → Areas m c w →
      ∃ t : Space, body m c = (fun x => t + x) '' body m b := by
  have hk := compact_body hs hw hz
  have hl := logbound hk
  have hcont := cont_vol hm hk
  have hp : ∃ b, 0 < vol m b := by
    refine ⟨fun _ => 1,vol_pos (hk _) ⟨0,interior_pt ?_⟩⟩
    simp
  have hmax := maximize _ w hw hcont (vol_scale m) hp (shift_body hm hw hz)
  obtain ⟨b,cb⟩ := stationary _ w (vol_scale m) hmax (by
    intro b hb
    choose e he using fun i => plane_exists (hm i) (b i)
    have h := total hl hcont hb (fun i => coord hm hr hk (strict_pt hm hb) i (he i))
    exact ⟨_,euler h,h⟩)
  refine ⟨b,good_body hk cb.1,fun i => ?_,fun c hc ha => ?_⟩
  · obtain ⟨e,he⟩ := plane_exists (hm i) (b i)
    refine ⟨e,he,?_⟩
    have h := (coord hm hr hk (strict_pt hm cb.1) i he).unique (cb.2.2 _)
    rw [show L w (Pi.single i 1) = w i by simp [L,Pi.single_apply]] at h
    exact (div_eq_iff (norm_pos_iff.mpr (hm i)).ne').mp h
  have dc : ∀ d, HasDerivAt (line (vol m) c d) (L w d) 0 := by
    apply total hl hcont hc
    intro i
    obtain ⟨e,he,h⟩ := ha i
    have h' := coord hm hr hk (strict_pt hm hc) i he
    rw [Measure.real,h,mul_div_cancel_right₀ _ (norm_pos_iff.mpr (hm i)).ne'] at h'
    exact h'
  have cc : Critical (vol m) w c := ⟨hc,euler dc,dc⟩
  have hv := le_antisymm (vol_le hl (vol_scale m) cb cc) (vol_le hl (vol_scale m) cc cb)
  apply rigid hm hk cb.1 hv
  apply maximal hl cb
  rw [Lscale,Ladd,cb.2.1,cc.2.1,hv]
  ring

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_514288.main := by
  intro k n w hi hs hn hex _ hw hz
  have hj : Function.Injective J := Function.LeftInverse.injective invol
  have h0 (i) : J (n i) ≠ 0 := fun h =>
    unit_ne (hn i) (hj (h.trans (map_zero J).symm))
  have hr (i j) (r : ℝ) (hp : 0 < r) (he : J (n i) = r • J (n j)) : i = j := by
    have eq := hj (he.trans (map_smul J r (n j)).symm)
    have hl : lorentz (n i) (n i) = r ^ 2 * lorentz (n j) (n j) := by
      rw [eq]; simp [lorentz]; ring
    have h1 : r = 1 := by
      rcases hn i with h|h <;> rcases hn j with g|g <;> rw [h,g] at hl <;> nlinarith
    exact hi (by simpa [h1] using eq)
  have hs' : Submodule.span ℝ (Set.range (J ∘ n)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, hs, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (fun x => ⟨J x, invol x⟩)
  have hz' : (∑ i, w i • J (n i)) = 0 := by
    simpa only [map_sum,map_smul,map_zero] using congrArg J hz
  have : Nonempty (Fin k) := ⟨hex.choose⟩
  obtain ⟨b,hb,ha,hu⟩ := finish (m := J ∘ n) h0 hr hs' hw hz'
  refine ⟨_,(equiv_real n hn _).mpr ⟨hb.1,hb.2.2,b,rfl,ha⟩,fun Q h => ?_⟩
  obtain ⟨hq,hqi,c,rfl,hc⟩ := (equiv_real n hn Q).mp h
  obtain ⟨t,ht⟩ := hu c (vol_pos hq hqi) hc
  exact ⟨LinearEquiv.refl ℝ Space,t,fun _ _ => rfl,ht⟩
