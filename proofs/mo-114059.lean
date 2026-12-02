import OMAStatements.S_mo_114059
import Mathlib

open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology

namespace OMA

private abbrev J : Set ℝ := Icc 0 1
private abbrev L : Set ℝ := Icc 0 (1 / 2)

private lemma zero_J : (0 : ℝ) ∈ J := by norm_num
private lemma one_J : (1 : ℝ) ∈ J := by norm_num
private lemma half_L : (1 / 2 : ℝ) ∈ L := by norm_num
private lemma zero_L : (0 : ℝ) ∈ L := by norm_num
private lemma L_sub : L ⊆ J := Icc_subset_Icc_right (by norm_num)

private lemma interval_subset {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) : Icc a b ⊆ J :=
  Icc_subset_Icc ha.1 hb.2

private lemma reflect_J {x : ℝ} (hx : x ∈ J) : 1 - x ∈ J := by
  exact ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

private structure LeftBranch (f : ℝ → ℝ) where
  g : ℝ → ℝ
  q : ℝ≥0
  q_lt : q < 1
  mono : Monotone g
  strict : StrictMonoOn g J
  maps : MapsTo g J L
  inverse : ∀ x ∈ J, f (g x) = x
  atZero : g 0 = 0
  atOne : g 1 = 1 / 2
  lip : LipschitzOnWith q g J
  concave : ConcaveOn ℝ J g

private noncomputable def leftBranch {f : ℝ → ℝ} (hm : StrictMonoOn f L)
    (h0 : f 0 = 0) (h1 : f (1 / 2) = 1) (hc : ContinuousOn f J)
    (hv : ConvexOn ℝ L f) {d : ℝ} (hd : HasDerivWithinAt f d J 0) (hd1 : 1 < d) :
    LeftBranch f := by
  classical
  have inv (x : ℝ) (hx : x ∈ J) : ∃ y ∈ L, f y = x := by
    have him := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (hc.mono L_sub)
    rw [h0, h1] at him
    exact him hx
  let g' (x : ℝ) := if hx : x ∈ J then (inv x hx).choose else 0
  let p (x : ℝ) := max 0 (min 1 x)
  have hp (x : ℝ) : p x ∈ J :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hp_eq {x : ℝ} (hx : x ∈ J) : p x = x := by
    simp [p, min_eq_right hx.2, max_eq_right hx.1]
  let g := g' ∘ p
  have hg (x : ℝ) : g x ∈ L := by
    simpa only [g, comp_apply, g', dif_pos (hp x)] using (inv (p x) (hp x)).choose_spec.1
  have hfg (x : ℝ) : f (g x) = p x := by
    simpa only [g, comp_apply, g', dif_pos (hp x)] using (inv (p x) (hp x)).choose_spec.2
  have hinv (x : ℝ) (hx : x ∈ J) : f (g x) = x := (hfg x).trans (hp_eq hx)
  have hmono : Monotone g := by
    intro x y hxy
    apply (hm.le_iff_le (hg x) (hg y)).mp
    rw [hfg, hfg]
    exact max_le_max le_rfl (min_le_min le_rfl hxy)
  have hstrict : StrictMonoOn g J := by
    intro x hx y hy hxy
    apply (hm.lt_iff_lt (hg x) (hg y)).mp
    rwa [hinv x hx, hinv y hy]
  have hg0 : g 0 = 0 := hm.injOn (hg 0) zero_L ((hinv 0 zero_J).trans h0.symm)
  have hg1 : g 1 = 1 / 2 := hm.injOn (hg 1) half_L ((hinv 1 one_J).trans h1.symm)
  have hdpos : 0 < d := by linarith
  let q : ℝ≥0 := ⟨d⁻¹, inv_nonneg.mpr hdpos.le⟩
  have sec {x y : ℝ} (hx : x ∈ L) (hy : y ∈ L) (hxy : x < y) :
      d * (y - x) ≤ f y - f x := by
    have hbase {z : ℝ} (hz : z ∈ L) (hz0 : 0 < z) : d ≤ slope f 0 z :=
      hv.le_slope_of_hasDerivWithinAt zero_L hz hz0 (hd.mono L_sub)
    have h : d ≤ slope f x y := by
      rcases hx.1.eq_or_lt with rfl | hx0
      · exact hbase hy hxy
      · exact (hbase hx hx0).trans (by
          simpa only [slope_def_field] using (hv.slope_mono_adjacent zero_L hy hx0 hxy))
    rw [slope_def_field] at h
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mp h
  have hg_le {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≤ y) :
      g y - g x ≤ (q : ℝ) * (y - x) := by
    rcases hxy.eq_or_lt with rfl | hxy
    · simp
    have hs := sec (hg x) (hg y) (hstrict hx hy hxy)
    rw [hinv x hx, hinv y hy] at hs
    change g y - g x ≤ d⁻¹ * (y - x)
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hdpos).2 (by simpa [mul_comm] using hs)
  have hlip : LipschitzOnWith q g J := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm (g x), dist_comm x]
      exact this y hy x hx (le_of_not_ge hxy)
    rw [dist_comm (g x), dist_comm x, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hmono hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hg_le hx hy hxy
  have hconc : ConcaveOn ℝ J g := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
    apply (hm.le_iff_le (hv.1 (hg x) (hg y) ha hb hab) (hg _)).mp
    rw [hinv _ hz]
    simpa only [hinv x hx, hinv y hy] using hv.2 (hg x) (hg y) ha hb hab
  exact ⟨g, q, inv_lt_one_of_one_lt₀ hd1, hmono, hstrict, fun x _ ↦ hg x,
    hinv, hg0, hg1, hlip, hconc⟩

private def Right {f : ℝ → ℝ} (B : LeftBranch f) (x : ℝ) : ℝ := 1 - B.g x

private lemma right_strict {f : ℝ → ℝ} (B : LeftBranch f) : StrictAntiOn (Right B) J :=
  fun _ hx _ hy hxy ↦ sub_lt_sub_left (B.strict hx hy hxy) _

private lemma right_maps {f : ℝ → ℝ} (B : LeftBranch f) : MapsTo (Right B) J J :=
  fun _ hx ↦ reflect_J (L_sub (B.maps hx))

private lemma left_maps {f : ℝ → ℝ} (B : LeftBranch f) : MapsTo B.g J J :=
  fun _ hx ↦ L_sub (B.maps hx)

private lemma right_lip {f : ℝ → ℝ} (B : LeftBranch f) : LipschitzOnWith B.q (Right B) J := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [show dist (Right B x) (Right B y) = dist (B.g x) (B.g y) by
    simp only [Right, Real.dist_eq]
    rw [abs_sub_comm (B.g x) (B.g y)]
    congr 1
    ring]
  exact B.lip.dist_le_mul x hx y hy

private noncomputable def weight {f : ℝ → ℝ} (B : LeftBranch f) (x : ℝ) : ℝ :=
  if x ≤ 0 then B.q else if 1 ≤ x then 0 else -derivWithin (-B.g) (Ioi x) x

private lemma weight_deriv {f : ℝ → ℝ} (B : LeftBranch f) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivWithinAt B.g (weight B x) (Ioi x) x := by
  have hx' : x ∈ interior J := by simpa [interior_Icc] using hx
  simpa only [weight, if_neg hx.1.not_ge, if_neg hx.2.not_ge, neg_neg] using
    (B.concave.neg.hasDerivWithinAt_rightDeriv_of_mem_interior hx').neg

private lemma weight_bound {f : ℝ → ℝ} (B : LeftBranch f) (x : ℝ) :
    0 ≤ weight B x ∧ weight B x ≤ B.q := by
  by_cases hx : x ≤ 0
  · simp [weight, hx]
  by_cases hx' : 1 ≤ x
  · simp [weight, hx, hx']
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hx, lt_of_not_ge hx'⟩
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (weight_deriv B hxI)
  have he : ∀ᶠ y in 𝓝[>] x, slope B.g x y ∈ Icc 0 (B.q : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hxI.2).filter_mono nhdsWithin_le_nhds]
      with y (hxy : x < y) hy
    have hxJ := Ioo_subset_Icc_self hxI
    have hyJ : y ∈ J := ⟨hxI.1.le.trans hxy.le, hy.le⟩
    have hm := sub_nonneg.mpr (B.mono hxy.le)
    have hl := B.lip.dist_le_mul y hyJ x hxJ
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hm, abs_of_nonneg (sub_nonneg.mpr hxy.le)] at hl
    rw [slope_def_field]
    exact ⟨div_nonneg hm (sub_nonneg.mpr hxy.le), (div_le_iff₀ (sub_pos.mpr hxy)).2 hl⟩
  exact isClosed_Icc.mem_of_tendsto hlim he

private lemma weight_anti {f : ℝ → ℝ} (B : LeftBranch f) : Antitone (weight B) := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · simpa only [weight, if_pos hx] using (weight_bound B y).2
  by_cases hy : 1 ≤ y
  · have hy' : ¬ y ≤ 0 := by linarith
    simpa only [weight, if_neg hy', if_pos hy] using (weight_bound B x).1
  have hx' : x < 1 := hxy.trans_lt (lt_of_not_ge hy)
  have hy' : 0 < y := (lt_of_not_ge hx).trans_le hxy
  have hxi : x ∈ interior J := by simpa [interior_Icc] using And.intro (lt_of_not_ge hx) hx'
  have hyi : y ∈ interior J := by simpa [interior_Icc] using And.intro hy' (lt_of_not_ge hy)
  simpa only [weight, if_neg hx, if_neg hx'.not_ge, if_neg hy'.not_ge, if_neg hy] using
    neg_le_neg (B.concave.neg.monotoneOn_rightDeriv hxi hyi hxy)

private lemma image_null {g : ℝ → ℝ} {q : ℝ≥0} {s : Set ℝ}
    (hg : LipschitzOnWith q g s) (hs : volume s = 0) : volume (g '' s) = 0 := by
  have h := hg.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, hs, mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

private lemma branch_substitution {φ w d : ℝ → ℝ} {q : ℝ≥0} {s : Set ℝ}
    (hs : MeasurableSet s) (hsJ : s ⊆ J) (hlip : LipschitzOnWith q φ J)
    (hinj : InjOn φ J)
    (hder : ∀ᵐ x ∂(volume.restrict s), HasDerivAt φ (d x) x ∧ |d x| = w x) :
    (∀ h : ℝ → ℝ, (∫ x in φ '' s, h x) = ∫ x in s, w x * h (φ x)) ∧
    (∀ h : ℝ → ℝ≥0∞, (∫⁻ x in φ '' s, h x) = ∫⁻ x in s, ENNReal.ofReal (w x) * h (φ x)) := by
  have hdiff : ∀ᵐ x ∂(volume.restrict s), DifferentiableAt ℝ φ x :=
    hder.mono fun _ hx ↦ hx.1.differentiableAt
  let t := s ∩ {x | DifferentiableAt ℝ φ x}
  have ht : MeasurableSet t := hs.inter (measurableSet_of_differentiableAt ℝ φ)
  have hts : t ⊆ s := inter_subset_left
  have hst : volume (s \ t) = 0 := by
    rw [ae_restrict_iff' hs, ae_iff] at hdiff
    have he : s \ t = {x | x ∈ s ∧ ¬ DifferentiableAt ℝ φ x} := by
      ext x
      simp [t]
    rw [he]
    simpa only [Classical.not_imp] using hdiff
  have hEq : t =ᵐ[volume] s := ae_eq_set.mpr
    ⟨by rw [sdiff_eq_empty.mpr hts, measure_empty], hst⟩
  have himg : φ '' t =ᵐ[volume] φ '' s := by
    apply ae_eq_set.mpr
    refine ⟨by rw [sdiff_eq_empty.mpr (image_mono hts), measure_empty], ?_⟩
    apply measure_mono_null _ (image_null (hlip.mono (sdiff_subset.trans hsJ)) hst)
    rintro z ⟨⟨y, hy, rfl⟩, hz⟩
    exact ⟨y, ⟨hy, fun hyt ↦ hz ⟨y, hyt, rfl⟩⟩, rfl⟩
  have hD (x : ℝ) (hx : x ∈ t) : HasDerivWithinAt φ (deriv φ x) t x :=
    hx.2.hasDerivAt.hasDerivWithinAt
  have hw : (fun x ↦ |deriv φ x|) =ᵐ[volume.restrict s] w :=
    hder.mono fun x hx ↦ by simpa only [hx.1.deriv] using hx.2
  constructor
  · intro h
    rw [← setIntegral_congr_set himg, integral_image_eq_integral_abs_deriv_smul ht hD
      (hinj.mono (hts.trans hsJ)), setIntegral_congr_set hEq]
    exact integral_congr_ae (hw.mono fun x hx ↦ by simp [hx, smul_eq_mul])
  · intro h
    rw [← Measure.restrict_congr_set himg, lintegral_image_eq_lintegral_abs_deriv_mul ht hD
      (hinj.mono (hts.trans hsJ)), Measure.restrict_congr_set hEq]
    exact lintegral_congr_ae (hw.mono fun x hx ↦ by simpa only using congrArg (fun z ↦ ENNReal.ofReal z * h (φ x)) hx)

private lemma branch_deriv_ae {f : ℝ → ℝ} (B : LeftBranch f) :
    ∀ᵐ x ∂(volume.restrict J), HasDerivAt B.g (weight B x) x := by
  have hD := B.lip.ae_differentiableWithinAt_real measurableSet_Icc
  have hI : ∀ᵐ x ∂(volume.restrict J), x ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hn (a : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := ae_iff.mpr (by simp)
    filter_upwards [hn 0, hn 1] with x h0 h1 hx
    exact ⟨lt_of_le_of_ne hx.1 h0.symm, lt_of_le_of_ne hx.2 h1⟩
  filter_upwards [hD, hI] with x hd hx
  have hd' := hd.differentiableAt (mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self)
  have he : weight B x = deriv B.g x := by
    rw [← (weight_deriv B hx).derivWithin (uniqueDiffWithinAt_Ioi x),
      hd'.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)]
  rw [he]
  exact hd'.hasDerivAt

private lemma left_substitution {f : ℝ → ℝ} (B : LeftBranch f) {s : Set ℝ}
    (hs : MeasurableSet s) (hsJ : s ⊆ J) :
    (∀ h : ℝ → ℝ, (∫ x in B.g '' s, h x) = ∫ x in s, weight B x * h (B.g x)) ∧
    (∀ h : ℝ → ℝ≥0∞, (∫⁻ x in B.g '' s, h x) =
      ∫⁻ x in s, ENNReal.ofReal (weight B x) * h (B.g x)) := by
  apply branch_substitution hs hsJ B.lip B.strict.injOn (d := weight B)
  filter_upwards [ae_mono (Measure.restrict_mono hsJ le_rfl) (branch_deriv_ae B)] with x hx
  exact ⟨hx, abs_of_nonneg (weight_bound B x).1⟩

private lemma right_substitution {f : ℝ → ℝ} (B : LeftBranch f) {s : Set ℝ}
    (hs : MeasurableSet s) (hsJ : s ⊆ J) :
    (∀ h : ℝ → ℝ, (∫ x in Right B '' s, h x) = ∫ x in s, weight B x * h (Right B x)) ∧
    (∀ h : ℝ → ℝ≥0∞, (∫⁻ x in Right B '' s, h x) =
      ∫⁻ x in s, ENNReal.ofReal (weight B x) * h (Right B x)) := by
  apply branch_substitution hs hsJ (right_lip B) (right_strict B).injOn (d := fun x ↦ -weight B x)
  filter_upwards [ae_mono (Measure.restrict_mono hsJ le_rfl) (branch_deriv_ae B)] with x hx
  exact ⟨hx.const_sub 1,
    by rw [abs_neg, abs_of_nonneg (weight_bound B x).1]⟩

private noncomputable def transfer {f : ℝ → ℝ} (B : LeftBranch f)
    (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  weight B x * (h (B.g x) + h (Right B x))

private def primitiveOp {f : ℝ → ℝ} (B : LeftBranch f) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  V (B.g x) - V (Right B x)

private def Controlled (s : Set ℝ) (h V : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≤ y → |h y - h x| ≤ V y - V x

private lemma controlled_mono {s : Set ℝ} {h V : ℝ → ℝ} (hV : Controlled s h V) :
    MonotoneOn V s :=
  fun _ hx _ hy hxy ↦ sub_nonneg.mp ((abs_nonneg _).trans (hV hx hy hxy))

private def Density (h : ℝ → ℝ) : Prop :=
  Measurable h ∧ (∀ x ∈ J, 0 ≤ h x) ∧ ∃ M : ℝ, ∀ x ∈ J, h x ≤ M

private lemma Density.integrable {h : ℝ → ℝ} (hh : Density h) :
    IntegrableOn h J := by
  obtain ⟨hm, hn, M, hM⟩ := hh
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict J) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  apply (integrable_const M).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := 0) (b := 1))]
    with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hn x hx)] using hM x hx

private lemma Density.intervalIntegrable {h : ℝ → ℝ} (hh : Density h)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    IntervalIntegrable h volume a b := by
  have hi : IntegrableOn h (uIcc a b) := hh.integrable.mono_set (by
    rw [uIcc_of_le hab]
    exact interval_subset ha hb)
  exact hi.intervalIntegrable

private lemma transfer_density {f : ℝ → ℝ} (B : LeftBranch f)
    {h : ℝ → ℝ} (hh : Density h) : Density (transfer B h) := by
  obtain ⟨hm, hn, M, hM⟩ := hh
  have hr : Measurable (Right B) := ((measurable_const.sub B.mono.measurable) :
    Measurable (fun x ↦ 1 - B.g x))
  refine ⟨(weight_anti B).measurable.mul
    ((hm.comp B.mono.measurable).add (hm.comp hr)), ?_, 2 * B.q * M, ?_⟩
  · intro x hx
    exact mul_nonneg (weight_bound B x).1
      (add_nonneg (hn _ (left_maps B hx)) (hn _ (right_maps B hx)))
  · intro x hx
    have hg := left_maps B hx
    have hrx := right_maps B hx
    have hb := mul_le_mul (weight_bound B x).2 (add_le_add (hM _ hg) (hM _ hrx))
      (add_nonneg (hn _ hg) (hn _ hrx)) B.q.coe_nonneg
    unfold transfer
    linarith

private lemma transfer_interval {f : ℝ → ℝ} (B : LeftBranch f)
    {h : ℝ → ℝ} (hh : Density h) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    (∫ x in a..b, transfer B h x) =
      (∫ x in B.g a..B.g b, h x) + ∫ x in Right B b..Right B a, h x := by
  have hsub := interval_subset ha hb
  have hL := (left_substitution B measurableSet_Icc hsub).1 h
  have hR := (right_substitution B measurableSet_Icc hsub).1 h
  have hg := B.mono hab
  have hr : Right B b ≤ Right B a := sub_le_sub_left hg 1
  rw [(B.lip.continuousOn.mono hsub).image_Icc_of_monotoneOn hab (B.mono.monotoneOn _)] at hL
  rw [((right_lip B).continuousOn.mono hsub).image_Icc_of_antitoneOn hab
    ((right_strict B).antitoneOn.mono hsub)] at hR
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hg,
    intervalIntegral.integral_of_le hr, ← integral_Icc_eq_integral_Ioc]
  rw [hL, hR]
  have hi {φ : ℝ → ℝ} (hm : Measurable φ) (hφ : MapsTo φ J J) :
      IntegrableOn (fun x ↦ weight B x * h (φ x)) (Icc a b) := by
    obtain ⟨M, hM⟩ := hh.2.2
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    apply (integrable_const ((B.q : ℝ) * M)).mono'
      ((weight_anti B).measurable.mul (hh.1.comp hm)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
    have hp := hh.2.1 _ (hφ (hsub hx))
    change ‖weight B x * h (φ x)‖ ≤ (B.q : ℝ) * M
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_bound B x).1 hp)]
    exact mul_le_mul (weight_bound B x).2 (hM _ (hφ (hsub hx))) hp B.q.coe_nonneg
  have hiR : IntegrableOn (fun x ↦ weight B x * h (Right B x)) (Icc a b) :=
    hi (measurable_const.sub B.mono.measurable) (right_maps B)
  simpa only [transfer, mul_add, Pi.add_apply] using
    (integral_add (hi B.mono.measurable (left_maps B)) hiR)

private lemma transfer_mass {f : ℝ → ℝ} (B : LeftBranch f) {h : ℝ → ℝ} (hh : Density h) :
    (∫ x in (0 : ℝ)..1, transfer B h x) = ∫ x in (0 : ℝ)..1, h x := by
  rw [transfer_interval B hh zero_J one_J (by norm_num), B.atZero, B.atOne, Right, Right,
    B.atZero, B.atOne]
  norm_num only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hhalf : (1 / 2 : ℝ) ∈ J := L_sub half_L
  exact intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable zero_J hhalf (by norm_num))
    (hh.intervalIntegrable hhalf one_J (by norm_num))

private lemma density_iterate {f : ℝ → ℝ} (B : LeftBranch f)
    {h : ℝ → ℝ} (hh : Density h) (n : ℕ) : Density ((transfer B)^[n] h) := by
  induction n with
  | zero => exact hh
  | succ n ih =>
    rw [iterate_succ_apply']
    exact transfer_density B ih

private lemma iterate_mass {f : ℝ → ℝ} (B : LeftBranch f)
    {h : ℝ → ℝ} (hh : Density h) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, ((transfer B)^[n] h) x) = ∫ x in (0 : ℝ)..1, h x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', transfer_mass B (density_iterate B hh n), ih]

private lemma primitive_endpoints {f : ℝ → ℝ} (B : LeftBranch f) (V : ℝ → ℝ) (n : ℕ) :
    ((primitiveOp B)^[n] V) 1 - ((primitiveOp B)^[n] V) 0 = V 1 - V 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply']
    simp only [primitiveOp, Right, B.atOne, B.atZero, sub_zero,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    linarith

private lemma density_le_average {h V : ℝ → ℝ} {a b : ℝ} (hh : Density h)
    (hV : Controlled J h V) (ha : a ∈ J) (hb : b ∈ J) (hab : a < b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    h x ≤ V b - V a + (∫ t in a..b, h t) / (b - a) := by
  have hm := controlled_mono hV
  have hs := interval_subset ha hb
  have hl (t : ℝ) (ht : t ∈ Icc a b) : h x - (V b - V a) ≤ h t := by
    rcases le_total x t with h | h
    · have h' := (abs_le.mp (hV (hs hx) (hs ht) h)).1
      linarith [hm ha (hs hx) hx.1, hm (hs ht) hb ht.2]
    · have h' := (abs_le.mp (hV (hs ht) (hs hx) h)).2
      linarith [hm ha (hs ht) ht.1, hm (hs hx) hb hx.2]
  have hi := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
    (hh.intervalIntegrable ha hb hab.le) hl
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hd : h x - (V b - V a) ≤ (∫ t in a..b, h t) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).2 (by rwa [mul_comm])
  linarith

private lemma transfer_control {f : ℝ → ℝ} (B : LeftBranch f)
    {h U₁ U₂ : ℝ → ℝ} {a b S : ℝ}
    (h₁ : Controlled (Icc (B.g a) (B.g b)) h U₁)
    (h₂ : Controlled (Icc (Right B b) (Right B a)) h U₂)
    (hS : ∀ x ∈ Icc a b, 0 ≤ h (B.g x) + h (Right B x) ∧ h (B.g x) + h (Right B x) ≤ S) :
    Controlled (Icc a b) (transfer B h)
      (fun x ↦ (B.q : ℝ) * (U₁ (B.g x) - U₂ (Right B x)) - S * weight B x) := by
  intro x hx y hy hxy
  have gx {z : ℝ} (hz : z ∈ Icc a b) : B.g z ∈ Icc (B.g a) (B.g b) :=
    ⟨B.mono hz.1, B.mono hz.2⟩
  have rx {z : ℝ} (hz : z ∈ Icc a b) : Right B z ∈ Icc (Right B b) (Right B a) :=
    ⟨sub_le_sub_left (B.mono hz.2) 1, sub_le_sub_left (B.mono hz.1) 1⟩
  have hL := h₁ (gx hx) (gx hy) (B.mono hxy)
  have hR := h₂ (rx hy) (rx hx) (sub_le_sub_left (B.mono hxy) 1)
  let A (t : ℝ) := h (B.g t) + h (Right B t)
  have hAA : |A y - A x| ≤
      (U₁ (B.g y) - U₂ (Right B y)) - (U₁ (B.g x) - U₂ (Right B x)) := by
    have e : A y - A x = (h (B.g y) - h (B.g x)) + (h (Right B y) - h (Right B x)) := by
      dsimp [A]
      ring
    rw [e]
    calc
      _ ≤ |h (B.g y) - h (B.g x)| + |h (Right B y) - h (Right B x)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm (h (Right B y))]; linarith
  have e : transfer B h y - transfer B h x =
      weight B y * (A y - A x) - (weight B x - weight B y) * A x := by
    dsimp [transfer, A]
    ring
  have hw := sub_nonneg.mpr (weight_anti B hxy)
  rw [e]
  calc
    _ ≤ |weight B y * (A y - A x)| + |(weight B x - weight B y) * A x| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (weight B y * (A y - A x)) (-((weight B x - weight B y) * A x))
    _ ≤ (B.q : ℝ) * ((U₁ (B.g y) - U₂ (Right B y)) - (U₁ (B.g x) - U₂ (Right B x))) +
          (weight B x - weight B y) * S := by
      rw [abs_mul, abs_mul, abs_of_nonneg (weight_bound B y).1, abs_of_nonneg hw,
        abs_of_nonneg (hS x hx).1]
      exact add_le_add (mul_le_mul (weight_bound B y).2 hAA (abs_nonneg _) B.q.coe_nonneg)
        (mul_le_mul_of_nonneg_left (hS x hx).2 hw)
    _ = _ := by ring

/-- An iterated transfer estimate, localized to an interval. -/
private lemma iterate_control {f : ℝ → ℝ} (B : LeftBranch f) (n : ℕ)
    (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h V : ℝ → ℝ}, Density h → Controlled J h V →
      let hₙ := (transfer B)^[n] h
      let Vₙ := (primitiveOp B)^[n] V
      let m := ∫ x in a..b, hₙ x
      (∀ x ∈ Icc a b, hₙ x ≤ (B.q : ℝ)^n * (Vₙ b - Vₙ a + C * m)) ∧
      ∃ U, Controlled (Icc a b) hₙ U ∧
        U b - U a ≤ ((n : ℝ) + 1) * (B.q : ℝ)^n * (Vₙ b - Vₙ a) +
          (n : ℝ) * (B.q : ℝ)^n * C * m := by
  induction n generalizing a b with
  | zero =>
    refine ⟨(b - a)⁻¹, inv_nonneg.mpr (sub_nonneg.mpr hab.le), ?_⟩
    intro h V hh hV
    dsimp
    refine ⟨fun x hx ↦ ?_, V, fun _ hx _ hy hxy ↦ hV (interval_subset ha hb hx)
      (interval_subset ha hb hy) hxy, by simp⟩
    simpa [div_eq_inv_mul] using density_le_average hh hV ha hb hab hx
  | succ n ih =>
    have hga := left_maps B ha
    have hgb := left_maps B hb
    have hra := right_maps B ha
    have hrb := right_maps B hb
    have hg := B.strict ha hb hab
    have hr := right_strict B ha hb hab
    obtain ⟨C₁, hC₁, ih₁⟩ := ih _ _ hga hgb hg
    obtain ⟨C₂, hC₂, ih₂⟩ := ih _ _ hrb hra hr
    let C := max C₁ C₂
    refine ⟨C, hC₁.trans (le_max_left _ _), ?_⟩
    intro h V hh hV
    simp only [iterate_succ_apply']
    let p : ℝ := B.q
    let k := (transfer B)^[n] h
    let W := (primitiveOp B)^[n] V
    let m₁ := ∫ x in B.g a..B.g b, k x
    let m₂ := ∫ x in Right B b..Right B a, k x
    let D₁ := W (B.g b) - W (B.g a)
    let D₂ := W (Right B a) - W (Right B b)
    have hk := density_iterate B hh n
    have hm₁ : 0 ≤ m₁ := intervalIntegral.integral_nonneg hg.le
      (fun x hx ↦ hk.2.1 x (interval_subset hga hgb hx))
    have hm₂ : 0 ≤ m₂ := intervalIntegral.integral_nonneg hr.le
      (fun x hx ↦ hk.2.1 x (interval_subset hrb hra hx))
    have hm : (∫ x in a..b, transfer B k x) = m₁ + m₂ :=
      transfer_interval B hk ha hb hab.le
    have hD : primitiveOp B W b - primitiveOp B W a = D₁ + D₂ := by
      dsimp [primitiveOp, D₁, D₂]
      ring
    obtain ⟨h₁, U₁, hU₁, hvar₁⟩ := ih₁ hh hV
    obtain ⟨h₂, U₂, hU₂, hvar₂⟩ := ih₂ hh hV
    change ∀ x ∈ Icc (B.g a) (B.g b), k x ≤ p^n * (D₁ + C₁ * m₁) at h₁
    change ∀ x ∈ Icc (Right B b) (Right B a), k x ≤ p^n * (D₂ + C₂ * m₂) at h₂
    change U₁ (B.g b) - U₁ (B.g a) ≤
      ((n : ℝ) + 1) * p^n * D₁ + (n : ℝ) * p^n * C₁ * m₁ at hvar₁
    change U₂ (Right B a) - U₂ (Right B b) ≤
      ((n : ℝ) + 1) * p^n * D₂ + (n : ℝ) * p^n * C₂ * m₂ at hvar₂
    have hC : C₁ * m₁ + C₂ * m₂ ≤ C * (m₁ + m₂) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hm₁)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hm₂)
    let S := p^n * (D₁ + D₂ + C * (m₁ + m₂))
    have hS (x : ℝ) (hx : x ∈ Icc a b) :
        0 ≤ k (B.g x) + k (Right B x) ∧ k (B.g x) + k (Right B x) ≤ S := by
      have hxJ := interval_subset ha hb hx
      refine ⟨add_nonneg (hk.2.1 _ (left_maps B hxJ)) (hk.2.1 _ (right_maps B hxJ)), ?_⟩
      calc
        _ ≤ p^n * (D₁ + C₁ * m₁) + p^n * (D₂ + C₂ * m₂) :=
          add_le_add (h₁ _ ⟨B.mono hx.1, B.mono hx.2⟩)
            (h₂ _ ⟨sub_le_sub_left (B.mono hx.2) 1, sub_le_sub_left (B.mono hx.1) 1⟩)
        _ ≤ S := by
          rw [← mul_add]
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg B.q.coe_nonneg _)
          linarith
    have hSp : 0 ≤ S := (hS a ⟨le_rfl, hab.le⟩).1.trans (hS a ⟨le_rfl, hab.le⟩).2
    have hvar : (U₁ (B.g b) - U₂ (Right B b)) - (U₁ (B.g a) - U₂ (Right B a)) ≤
        ((n : ℝ) + 1) * p^n * (D₁ + D₂) + (n : ℝ) * p^n * C * (m₁ + m₂) := by
      have h := mul_le_mul_of_nonneg_left hC (mul_nonneg (Nat.cast_nonneg n)
        (pow_nonneg B.q.coe_nonneg n))
      linarith [hvar₁, hvar₂, h]
    change (∀ x ∈ Icc a b, transfer B k x ≤
        p^(n+1) * (primitiveOp B W b - primitiveOp B W a + C * _)) ∧
      ∃ U, Controlled (Icc a b) (transfer B k) U ∧
        U b - U a ≤ ((↑(n+1) : ℝ) + 1) * p^(n+1) *
          (primitiveOp B W b - primitiveOp B W a) + (↑(n+1) : ℝ) * p^(n+1) * C * _
    rw [hm, hD]
    constructor
    · intro x hx
      calc
        transfer B k x ≤ p * S :=
          mul_le_mul (weight_bound B x).2 (hS x hx).2 (hS x hx).1 B.q.coe_nonneg
        _ = _ := by simp only [S, pow_succ]; ring
    · refine ⟨fun x ↦ p * (U₁ (B.g x) - U₂ (Right B x)) - S * weight B x,
        transfer_control B hU₁ hU₂ hS, ?_⟩
      have hw : weight B a - weight B b ≤ p :=
        sub_le_iff_le_add.mpr ((weight_bound B a).2.trans
          (le_add_of_nonneg_right (weight_bound B b).1))
      have hwb := mul_le_mul_of_nonneg_left hw hSp
      have hvl := mul_le_mul_of_nonneg_left hvar B.q.coe_nonneg
      simp only [Nat.cast_add, Nat.cast_one, pow_succ, S] at hwb ⊢
      linarith [hwb, hvl]

private lemma density_one : Density (fun _ : ℝ ↦ 1) :=
  ⟨measurable_const, fun _ _ ↦ zero_le_one, 1, fun _ _ ↦ le_rfl⟩

private lemma iterate_mass_one {f : ℝ → ℝ} (B : LeftBranch f) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, ((transfer B)^[n] (fun _ ↦ 1)) x) = 1 := by
  rw [iterate_mass B density_one n]
  norm_num

private lemma iterate_sup_bound {f : ℝ → ℝ} (B : LeftBranch f) {h : ℝ → ℝ}
    (hh : Density h) {M : ℝ} (hM : ∀ x ∈ J, h x ≤ M) (n : ℕ) :
    ∀ x ∈ J, ((transfer B)^[n] h) x ≤ (2 : ℝ)^n * M := by
  induction n with
  | zero => simpa only [iterate_zero_apply, pow_zero, one_mul] using hM
  | succ n ih =>
    intro x hx
    rw [iterate_succ_apply', transfer]
    have h₁ := ih _ (left_maps B hx)
    have h₂ := ih _ (right_maps B hx)
    have hN := (density_iterate B hh n).2.1
    have hsum : 0 ≤ ((transfer B)^[n] h) (B.g x) + ((transfer B)^[n] h) (Right B x) :=
      add_nonneg (hN _ (left_maps B hx)) (hN _ (right_maps B hx))
    have hw : weight B x ≤ 1 := (weight_bound B x).2.trans (NNReal.coe_le_coe.mpr B.q_lt.le)
    have ht := mul_le_mul hw (add_le_add h₁ h₂) hsum zero_le_one
    rw [pow_succ]
    linarith

/-- All iterated densities obtained from the constant density have a common bound. -/
private lemma uniform_density_bound {f : ℝ → ℝ} (B : LeftBranch f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ x ∈ J, ((transfer B)^[n] (fun _ ↦ 1)) x ≤ M := by
  let p : ℝ := B.q
  have hp0 : 0 ≤ p := B.q.coe_nonneg
  have hp1 : p < 1 := NNReal.coe_lt_coe.mpr B.q_lt
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * p^n) atTop (𝓝 0) := by
    have ht := (tendsto_self_mul_const_pow_of_lt_one hp0 hp1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1)
    rw [add_zero] at ht
    convert ht using 1
    funext n
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  let k := N + 1
  have hk : 0 < k := Nat.succ_pos _
  have hcoef : ((k : ℝ) + 1) * p^k ≤ 1 / 2 := (hN k (Nat.le_succ N)).le
  obtain ⟨C, hC0, hC⟩ := iterate_control B k 0 1 zero_J one_J zero_lt_one
  let A := (k : ℝ) * p^k * C
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) hC0
  let K := 2 * A
  have hK0 : 0 ≤ K := mul_nonneg (by norm_num) hA0
  let h₀ : ℝ → ℝ := fun _ ↦ 1
  have hblock (n : ℕ) : ∃ U, Controlled J ((transfer B)^[k*n] h₀) U ∧ U 1 - U 0 ≤ K := by
    induction n with
    | zero =>
      exact ⟨fun _ ↦ 0, fun _ _ _ _ _ ↦ by simp [h₀], by simpa using hK0⟩
    | succ n ih =>
      obtain ⟨V, hV, hVlim⟩ := ih
      have hh := density_iterate B density_one (k*n)
      obtain ⟨_, U, hU, hUlim⟩ := hC hh hV
      rw [primitive_endpoints, ← iterate_add_apply, iterate_mass_one] at hUlim
      have hV0 := sub_nonneg.mpr (controlled_mono hV zero_J one_J zero_le_one)
      have haux := mul_le_mul hcoef hVlim hV0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine ⟨U, ?_, ?_⟩
      · rwa [Nat.mul_succ, Nat.add_comm, iterate_add_apply]
      · change ((k : ℝ) + 1) * p^k * (V 1 - V 0) ≤ 1 / 2 * K at haux
        change U 1 - U 0 ≤ ((k : ℝ) + 1) * p^k * (V 1 - V 0) + A * 1 at hUlim
        dsimp [K] at *
        linarith
  have hblockSup (n : ℕ) : ∀ x ∈ J, ((transfer B)^[k*n] h₀) x ≤ K + 1 := by
    intro x hx
    obtain ⟨U, hU, hUlim⟩ := hblock n
    have he := density_le_average (density_iterate B density_one (k*n)) hU
      zero_J one_J zero_lt_one hx
    rw [iterate_mass_one] at he
    norm_num at he
    linarith
  refine ⟨(2 : ℝ)^k * (K + 1), mul_nonneg (by positivity) (by linarith), ?_⟩
  intro n x hx
  have hn := Nat.mod_add_div n k
  nth_rw 1 [← hn]
  rw [iterate_add_apply]
  refine (iterate_sup_bound B (density_iterate B density_one (k * (n / k)))
    (hblockSup (n / k)) (n % k) x hx).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.mod_lt n hk).le) (by linarith)

private def intervalMap (f : ℝ → ℝ) (hf : MapsTo f J J) (x : unitInterval) : unitInterval :=
  ⟨f x, hf x.property⟩

private lemma continuous_intervalMap {f : ℝ → ℝ} (hf : MapsTo f J J)
    (hc : ContinuousOn f J) : Continuous (intervalMap f hf) :=
  hc.domRestrict.subtype_mk _

private noncomputable def densityMeasure (h : ℝ → ℝ) : Measure unitInterval :=
  (volume.withDensity (fun x ↦ ENNReal.ofReal (h x))).comap ((↑) : unitInterval → ℝ)

private lemma density_apply (h : ℝ → ℝ) {s : Set unitInterval} (hs : MeasurableSet s) :
    densityMeasure h s = ∫⁻ x in (↑) '' s, ENNReal.ofReal (h x) := by
  rw [densityMeasure, comap_subtype_coe_apply measurableSet_Icc,
    withDensity_apply _ ((MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' hs)]

private lemma density_probability {h : ℝ → ℝ} (hh : Density h)
    (hn : (∫ x in (0 : ℝ)..1, h x) = 1) : IsProbabilityMeasure (densityMeasure h) := by
  constructor
  rw [density_apply h MeasurableSet.univ, image_univ, Subtype.range_coe]
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict J] h := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
    exact hh.2.1 x hx
  rw [← ofReal_integral_eq_lintegral_ofReal hh.integrable hnn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hn, ENNReal.ofReal_one]

private lemma density_domination {h : ℝ → ℝ} {M : ℝ} (hM : ∀ x ∈ J, h x ≤ M) :
    densityMeasure h ≤ ENNReal.ofReal M • (volume : Measure unitInterval) := by
  rw [Measure.le_iff]
  intro s hs
  rw [density_apply h hs, Measure.smul_apply, smul_eq_mul, volume_set_coe_def,
    comap_subtype_coe_apply measurableSet_Icc, ← Measure.restrict_apply_univ, ← lintegral_const]
  have hm := (MeasurableEmbedding.subtype_coe (s := J) measurableSet_Icc).measurableSet_image' hs
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hm] with x hx
  obtain ⟨y, _, rfl⟩ := hx
  exact ENNReal.ofReal_le_ofReal (hM y y.property)

private lemma measurable_branch_image {φ : ℝ → ℝ}
    (hc : ContinuousOn φ J) (hi : InjOn φ J) {s : Set unitInterval} (hs : MeasurableSet s) :
    MeasurableSet (φ '' (↑) '' s) := by
  rw [image_image]
  have he : MeasurableEmbedding (J.domRestrict φ) :=
    (hc.domRestrict.isClosedEmbedding (fun x y h ↦ Subtype.ext (hi x.property y.property h))).measurableEmbedding
  exact he.measurableSet_image' hs

private lemma preimage_branches {f : ℝ → ℝ} (B : LeftBranch f)
    (hf : MapsTo f J J) (hm : StrictMonoOn f L) (hsym : ∀ x ∈ J, f x = f (1 - x))
    (s : Set unitInterval) :
    (↑) '' (intervalMap f hf ⁻¹' s) = B.g '' (↑) '' s ∪ Right B '' (↑) '' s := by
  let F := intervalMap f hf
  let t : Set ℝ := (↑) '' s
  change (↑) '' (F ⁻¹' s) = B.g '' t ∪ Right B '' t
  have hright (y : ℝ) (hy : y ∈ J) : f (Right B y) = y :=
    (hsym (B.g y) (left_maps B hy)).symm.trans (B.inverse y hy)
  have hsub {φ : ℝ → ℝ} (hφ : MapsTo φ J J) (hi : ∀ y ∈ J, f (φ y) = y) :
      φ '' t ⊆ (↑) '' (F ⁻¹' s) := by
    rintro z ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨⟨φ x, hφ x.property⟩, ?_, rfl⟩
    have e : F ⟨φ x, hφ x.property⟩ = x := Subtype.ext (hi x x.property)
    change F ⟨φ x, hφ x.property⟩ ∈ s
    rwa [e]
  apply subset_antisymm _ (union_subset (hsub (left_maps B) B.inverse) (hsub (right_maps B) hright))
  rintro z ⟨x, hx, rfl⟩
  have hfx : f x ∈ J := hf x.property
  have ht : f x ∈ t := ⟨F x, hx, rfl⟩
  by_cases hxL : (x : ℝ) ≤ 1 / 2
  · exact Or.inl ⟨f x, ht, hm.injOn (B.maps hfx) ⟨x.property.1, hxL⟩ (B.inverse _ hfx)⟩
  · have hyL : 1 - (x : ℝ) ∈ L := ⟨sub_nonneg.mpr x.property.2, by linarith⟩
    have e := hm.injOn (B.maps hfx) hyL ((B.inverse _ hfx).trans (hsym x x.property))
    exact Or.inr ⟨f x, ht, by simp only [Right, e]; ring⟩

private lemma transfer_push {f : ℝ → ℝ} (B : LeftBranch f)
    (hf : MapsTo f J J) (hm : StrictMonoOn f L) (hsym : ∀ x ∈ J, f x = f (1 - x))
    (hc : ContinuousOn f J) {h : ℝ → ℝ} (hh : Density h) :
    (densityMeasure h).map (intervalMap f hf) = densityMeasure (transfer B h) := by
  have hF := (continuous_intervalMap hf hc).measurable
  ext s hs
  rw [Measure.map_apply hF hs, density_apply h (hF hs), density_apply (transfer B h) hs,
    preimage_branches B hf hm hsym]
  let t : Set ℝ := (↑) '' s
  let H : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h x)
  change (∫⁻ x in B.g '' t ∪ Right B '' t, H x) = ∫⁻ x in t, ENNReal.ofReal (transfer B h x)
  have ht := (MeasurableEmbedding.subtype_coe (s := J) measurableSet_Icc).measurableSet_image' hs
  have htJ : t ⊆ J := by rintro x ⟨y, _, rfl⟩; exact y.property
  have hg := measurable_branch_image B.lip.continuousOn B.strict.injOn hs
  have hr := measurable_branch_image (right_lip B).continuousOn (right_strict B).injOn hs
  have hdis : AEDisjoint (volume : Measure ℝ) (B.g '' t) (Right B '' t) := by
    apply measure_mono_null _ (measure_singleton (1 / 2 : ℝ))
    rintro x ⟨⟨y, hy, hyx⟩, ⟨z, hz, hzx⟩⟩
    have hy' := (B.maps (htJ hy)).2
    have hz' := (B.maps (htJ hz)).2
    change 1 - B.g z = x at hzx
    exact mem_singleton_iff.mpr (by linarith)
  rw [← withDensity_apply _ (hg.union hr),
    measure_union₀ hr.nullMeasurableSet (hdis.of_absolutelyContinuous
      (withDensity_absolutelyContinuous volume H)),
    withDensity_apply _ hg, withDensity_apply _ hr,
    (left_substitution B ht htJ).2 H, (right_substitution B ht htJ).2 H]
  have hm₁ : Measurable (fun x ↦ ENNReal.ofReal (weight B x) * H (B.g x)) :=
    (ENNReal.measurable_ofReal.comp (weight_anti B).measurable).mul
      ((ENNReal.measurable_ofReal.comp hh.1).comp B.mono.measurable)
  rw [← lintegral_add_left hm₁]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) ht] with x hx
  have h₁ := hh.2.1 _ (left_maps B (htJ hx))
  have h₂ := hh.2.1 _ (right_maps B (htJ hx))
  dsimp only [H, transfer]
  rw [ENNReal.ofReal_mul (weight_bound B x).1, ENNReal.ofReal_add h₁ h₂, mul_add]

/-- Cesàro averages of a dominated probability orbit have an invariant, dominated limit. -/
private lemma invariant_of_dominated_orbit {F : unitInterval → unitInterval}
    (hF : Continuous F) (ν : ℕ → Measure unitInterval) (hν : ∀ n, IsProbabilityMeasure (ν n))
    (hmap : ∀ n, (ν n).map F = ν (n + 1)) (D : Measure unitInterval) [D.OuterRegular]
    (hdom : ∀ n, ν n ≤ D) :
    ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧ μ ≤ D ∧ MeasurePreserving F μ μ := by
  let c (n : ℕ) : ℝ≥0∞ := (n + 1 : ℕ)
  let A (n : ℕ) := (c n)⁻¹ • ∑ i ∈ Finset.range (n + 1), ν i
  have hc0 (n : ℕ) : c n ≠ 0 := by simp [c]
  have hcT (n : ℕ) : c n ≠ ∞ := ENNReal.natCast_ne_top _
  have hA (n : ℕ) : IsProbabilityMeasure (A n) := by
    constructor
    simp only [A, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      fun i ↦ (hν i).measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range]
    exact ENNReal.inv_mul_cancel (hc0 n) (hcT n)
  have hAD (n : ℕ) : A n ≤ D := by
    rw [Measure.le_iff]
    intro s hs
    simp only [A, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    calc
      _ ≤ (c n)⁻¹ * ∑ i ∈ Finset.range (n+1), D s :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ Measure.le_iff.mp (hdom i) s hs)) zero_le
      _ = D s := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact ENNReal.inv_mul_cancel_left (hc0 n) (hcT n)
  let P (n : ℕ) : ProbabilityMeasure unitInterval := ⟨A n, hA n⟩
  obtain ⟨μ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq P
  have hμdom : (μ : Measure unitInterval) ≤ D := by
    have hopen (s : Set unitInterval) (hs : IsOpen s) : (μ : Measure unitInterval) s ≤ D s :=
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hs).trans
        (liminf_le_of_frequently_le (Eventually.of_forall (fun n ↦
          Measure.le_iff.mp (hAD (φ n)) s hs.measurableSet)).frequently)
    rw [Measure.le_iff]
    intro s _
    rw [s.measure_eq_iInf_isOpen D]
    exact le_iInf₂ fun U hU ↦ le_iInf fun hUo ↦
      (measure_mono hU).trans (hopen U hUo)
  have hAm (n : ℕ) : (A n).map F =
      (c n)⁻¹ • ∑ i ∈ Finset.range (n + 1), ν (i + 1) := by
    simp only [A, Measure.map_smul, Measure.map_finset_sum hF.measurable.aemeasurable, hmap]
  have ht (ψ : BoundedContinuousFunction unitInterval ℝ) :
      Tendsto (fun n ↦ (∫ x, ψ x ∂((A n).map F)) - ∫ x, ψ x ∂(A n)) atTop (𝓝 0) := by
    let a (n : ℕ) := ∫ x, ψ x ∂(ν n)
    have hi (n : ℕ) : Integrable ψ (ν n) := by
      have := hν n
      exact ψ.integrable (μ := ν n)
    have he (n : ℕ) :
        (∫ x, ψ x ∂((A n).map F)) - (∫ x, ψ x ∂(A n)) =
          ((n : ℝ) + 1)⁻¹ * (a (n + 1) - a 0) := by
      rw [hAm, show A n = (c n)⁻¹ • ∑ i ∈ Finset.range (n+1), ν i from rfl,
        integral_smul_measure, integral_smul_measure,
        integral_finsetSum_measure (fun i _ ↦ hi (i + 1)),
        integral_finsetSum_measure (fun i _ ↦ hi i)]
      simp only [ENNReal.toReal_inv, c, Nat.cast_add, Nat.cast_one, smul_eq_mul,
        ← mul_sub]
      congr 1
      change (∑ i ∈ Finset.range (n+1), a (i + 1)) -
        (∑ i ∈ Finset.range (n+1), a i) = a (n+1) - a 0
      have hsum := (Finset.sum_range_succ' a (n+1)).symm.trans (Finset.sum_range_succ a (n+1))
      linarith only [hsum]
    simp only [he]
    have hna (n : ℕ) : ‖a n‖ ≤ ‖ψ‖ := by
      have := hν n
      simpa [a] using norm_integral_le_of_norm_le_const (μ := ν n)
        (Eventually.of_forall ψ.norm_coe_le_norm)
    have hlim0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hlim0.mul_const (2 * ‖ψ‖))
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by linarith [hna (n+1), hna 0])) (by positivity)
  have hlimF := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (P ∘ φ) μ hlim hF
  have hinv : μ.map hF.measurable.aemeasurable = μ := by
    apply tendsto_nhds_unique hlimF
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro ψ
    have h := (ht ψ).comp hφ.tendsto_atTop
    have hψ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim ψ
    change Tendsto (fun n ↦ ∫ x, ψ x ∂(A (φ n))) atTop (𝓝 (∫ x, ψ x ∂↑μ)) at hψ
    change Tendsto (fun n ↦ ∫ x, ψ x ∂((A (φ n)).map F)) atTop (𝓝 (∫ x, ψ x ∂↑μ))
    simpa only [comp_apply, sub_add_cancel, zero_add] using h.add hψ
  refine ⟨μ, inferInstance, hμdom, hF.measurable, ?_⟩
  simpa only [ProbabilityMeasure.toMeasure_map] using
    congrArg ((↑) : ProbabilityMeasure unitInterval → Measure unitInterval) hinv

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_114059.main := by
  rintro f hf ⟨hm, h0, h1⟩ hsym ⟨d, hd, hd1⟩ ⟨hv, _, _, _⟩ hc
  let B := leftBranch hm h0 h1 hc hv hd hd1
  obtain ⟨M, _, hM⟩ := uniform_density_bound B
  let ν (n : ℕ) := densityMeasure ((transfer B)^[n] (fun _ ↦ 1))
  have hν (n : ℕ) : IsProbabilityMeasure (ν n) :=
    density_probability (density_iterate B density_one n) (iterate_mass_one B n)
  have hmap (n : ℕ) : (ν n).map (intervalMap f hf) = ν (n + 1) := by
    simp only [ν, iterate_succ_apply']
    exact transfer_push B hf hm hsym hc (density_iterate B density_one n)
  let D := ENNReal.ofReal M • (volume : Measure unitInterval)
  have : D.OuterRegular := Measure.OuterRegular.smul _ ENNReal.ofReal_ne_top
  obtain ⟨μ, hμ, hle, hpres⟩ := invariant_of_dominated_orbit (continuous_intervalMap hf hc) ν hν
    hmap D (fun n ↦ density_domination (hM n))
  refine ⟨μ, hμ, ?_, hpres⟩
  rw [← volume_set_coe_def]
  exact (Measure.absolutelyContinuous_of_le hle).trans Measure.smul_absolutelyContinuous
