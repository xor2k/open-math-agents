import OMAStatements.S_mo_511105

open Filter Set
open scoped Topology

namespace OMA.Mo511105

private abbrev Triple := ℂ × ℂ × ℂ

private noncomputable def f (z : ℂ) : ℂ := z + Complex.sin z

private noncomputable def total (p : Triple) : ℂ := (p.1 + p.2.1 + p.2.2) / 2

-- In pairwise-sum coordinates, the three values of f coincide and their
-- common value is half the sum of the coordinates.
private def V : Set Triple :=
  {p | f p.1 = total p ∧ f p.2.1 = total p ∧ f p.2.2 = total p}

private lemma continuous_total : Continuous total := by
  unfold total
  fun_prop

private lemma isClosed_V : IsClosed V := by
  have hf : Continuous f := continuous_id.add Complex.continuous_sin
  exact (isClosed_eq (hf.comp continuous_fst) continuous_total).inter
    ((isClosed_eq (hf.comp (continuous_fst.comp continuous_snd)) continuous_total).inter
      (isClosed_eq (hf.comp (continuous_snd.comp continuous_snd)) continuous_total))

-- A critical coordinate would force the other two coordinates to coincide
-- and to give a nonzero real fixed point of sine.
private lemma regular {u v w s : ℂ} (hu : f u = s) (hv : f v = s) (hw : f w = s)
    (hs : u + v + w = 2 * s) : 1 + Complex.cos u ≠ 0 := by
  intro hc
  have hcos : Complex.cos u = -1 := by linear_combination hc
  have hsin : Complex.sin u = 0 := by
    have h := Complex.sin_sq_add_cos_sq u
    rw [hcos] at h
    exact sq_eq_zero_iff.mp (by linear_combination h : Complex.sin u ^ 2 = 0)
  have hus : u = s := by simpa [f, hsin] using hu
  have hwu : w = u - v := by linear_combination hs - 2 * hus
  have hsinwv : Complex.sin w = Complex.sin v := by
    rw [hwu, Complex.sin_sub, hsin, hcos]
    ring
  unfold f at hv hw
  have hvw : v = w := by linear_combination hv - hw + hsinwv
  have huv : u = 2 * v := by linear_combination -hs + 2 * hus - hvw
  have hfix : Complex.sin v = v := by linear_combination hv - hus + huv
  obtain ⟨k, hk⟩ := Complex.cos_eq_neg_one_iff.mp hcos
  let r : ℝ := Real.pi + k * (2 * Real.pi)
  have hru : (r : ℂ) = u := by simpa [r] using hk
  have hrv : ((r / 2 : ℝ) : ℂ) = v := by
    push_cast
    linear_combination (hru + huv) / 2
  have hr0 : r / 2 ≠ 0 := by
    intro hr
    rw [hr, Complex.ofReal_zero] at hrv
    rw [← hrv, mul_zero] at huv
    norm_num [huv] at hcos
  rw [← hrv] at hfix
  have hfixReal : Real.sin (r / 2) = r / 2 := by exact_mod_cast hfix
  exact (Real.abs_sin_lt_abs hr0).ne (congrArg abs hfixReal)

private lemma regular_V {p : Triple} (hp : p ∈ V) :
    1 + Complex.cos p.1 ≠ 0 ∧ 1 + Complex.cos p.2.1 ≠ 0 ∧ 1 + Complex.cos p.2.2 ≠ 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := hp
  refine ⟨regular h₁ h₂ h₃ ?_, regular h₂ h₃ h₁ ?_, regular h₃ h₁ h₂ ?_⟩ <;>
    unfold total <;> ring

private lemma local_inverse {z s : ℂ} (hz : f z = s) (hreg : 1 + Complex.cos z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧
      (∀ᶠ t in 𝓝 z, g (f t) = t) ∧ (∀ᶠ t in 𝓝 s, f (g t) = t) := by
  subst s
  have h : AnalyticAt ℂ f z := analyticAt_id.add Complex.analyticAt_sin
  have hd : deriv f z = 1 + Complex.cos z :=
    ((hasDerivAt_id z).add (Complex.hasDerivAt_sin z)).deriv
  have hn : deriv f z ≠ 0 := hd ▸ hreg
  exact ⟨h.hasStrictDerivAt.localInverse _ _ _ hn, h.analyticAt_localInverse hn,
    h.hasStrictDerivAt.eventually_left_inverse hn, h.hasStrictDerivAt.eventually_right_inverse hn⟩

private lemma derived_subset : derivedSet V ⊆ V :=
  (isClosed_iff_derivedSet_subset V).mp isClosed_V

-- At an accumulation point, the sum of the three local inverses is identically
-- twice the parameter, so nearby parameters also give accumulation points.
private lemma local_curve {p : Triple} (hp : p ∈ derivedSet V) :
    ∃ g : ℂ → Triple, ContinuousAt g (total p) ∧ g (total p) = p ∧
      ∀ᶠ t in 𝓝 (total p), g t ∈ derivedSet V ∧ total (g t) = t := by
  have hpV := derived_subset hp
  obtain ⟨hn₁, hn₂, hn₃⟩ := regular_V hpV
  obtain ⟨g₁, ha₁, hl₁, hr₁⟩ := local_inverse hpV.1 hn₁
  obtain ⟨g₂, ha₂, hl₂, hr₂⟩ := local_inverse hpV.2.1 hn₂
  obtain ⟨g₃, ha₃, hl₃, hr₃⟩ := local_inverse hpV.2.2 hn₃
  let g : ℂ → Triple := fun t => (g₁ t, g₂ t, g₃ t)
  have hag : AnalyticAt ℂ g (total p) := ha₁.prod (ha₂.prod ha₃)
  have haTotal : AnalyticAt ℂ (fun t => total (g t)) (total p) := by
    change AnalyticAt ℂ (fun t => (g₁ t + g₂ t + g₃ t) / 2) (total p)
    simp only [div_eq_mul_inv]
    exact ((ha₁.add ha₂).add ha₃).mul analyticAt_const
  have hleft : ∀ᶠ q in 𝓝 p, q ∈ V → g (total q) = q := by
    filter_upwards [(continuous_fst.tendsto p).eventually hl₁,
      ((continuous_fst.comp continuous_snd).tendsto p).eventually hl₂,
      ((continuous_snd.comp continuous_snd).tendsto p).eventually hl₃] with q h₁ h₂ h₃ hq
    obtain ⟨e₁, e₂, e₃⟩ := hq
    exact Prod.ext (e₁ ▸ h₁) (Prod.ext (e₂ ▸ h₂) (e₃ ▸ h₃))
  have hg₀ := hleft.self_of_nhds hpV
  have htotal : ∀ᶠ t in 𝓝 (total p), total (g t) = t := by
    apply (haTotal.frequently_eq_iff_eventually_eq analyticAt_id).mp
    apply frequently_nhdsWithin_iff.mpr
    apply (continuous_total.tendsto p).frequently
    refine ((accPt_iff_frequently.mp hp).and_eventually hleft).mono ?_
    rintro q ⟨⟨hne, hq⟩, h⟩
    have hq' := h hq
    refine ⟨congrArg total hq', ?_⟩
    change total q ≠ total p
    intro he
    rw [he, hg₀] at hq'
    exact hne hq'.symm
  have hnear : ∀ᶠ t in 𝓝 (total p), g t ∈ V ∧ total (g t) = t := by
    filter_upwards [hr₁, hr₂, hr₃, htotal] with t h₁ h₂ h₃ ht
    exact ⟨⟨h₁.trans ht.symm, h₂.trans ht.symm, h₃.trans ht.symm⟩, ht⟩
  refine ⟨g, hag.continuousAt, hg₀, ?_⟩
  filter_upwards [hnear.eventually_nhds, hag.eventually_analyticAt] with t ht hat
  have ht₀ := ht.self_of_nhds
  refine ⟨accPt_iff_frequently.mpr ?_, ht₀.2⟩
  apply hat.continuousAt.tendsto.frequently
  have hne : ∃ᶠ w in 𝓝 t, w ≠ t :=
    frequently_iff_neBot.mpr (inferInstance : NeBot (𝓝[≠] t))
  refine (hne.and_eventually ht).mono ?_
  rintro w ⟨hw, hwV, htw⟩
  refine ⟨?_, hwV⟩
  intro he
  exact hw (htw.symm.trans ((congrArg total he).trans ht₀.2))

private lemma sin_growth (z : ℂ) : 3 * |z.im| ≤ ‖Complex.sin z‖ + 10 := by
  have hs : Real.sinh |z.im| ≤ ‖Complex.sin z‖ := by
    have h := abs_norm_sub_norm_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
    have h₁ : (-z * Complex.I).re = z.im := by simp [Complex.mul_re]
    have h₂ : (z * Complex.I).re = -z.im := by simp [Complex.mul_re]
    rw [Complex.norm_exp, Complex.norm_exp, h₁, h₂] at h
    rw [← Real.abs_sinh, Real.sinh_eq, abs_div, Complex.sin, norm_div, norm_mul]
    simpa using div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)
  have h₁ := Real.quadratic_le_exp_of_nonneg (abs_nonneg z.im)
  have h₂ : Real.exp (-|z.im|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  rw [Real.sinh_eq] at hs
  nlinarith [sq_nonneg (|z.im| - 5)]

private def maxAbsRe (p : Triple) : ℝ := max |p.1.re| (max |p.2.1.re| |p.2.2.re|)

private lemma continuous_maxAbsRe : Continuous maxAbsRe := by
  unfold maxAbsRe
  fun_prop

-- Bounded real parts force bounded imaginary parts because sine grows
-- faster than the common value can grow in the equations defining V.
private lemma norm_le_of_maxAbsRe {p : Triple} {r : ℝ} (hp : p ∈ V)
    (hr : maxAbsRe p ≤ r) : ‖p‖ ≤ 6 * r + 20 := by
  have hn₁ := norm_fst_le p
  have hn₂ := (norm_fst_le p.2).trans (norm_snd_le p)
  have hn₃ := (norm_snd_le p.2).trans (norm_snd_le p)
  have htotal : ‖total p‖ ≤ 3 * ‖p‖ / 2 := by
    rw [total, norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
    linarith [norm_add_le p.1 p.2.1, norm_add_le (p.1 + p.2.1) p.2.2]
  have hcoord (z : ℂ) (h : f z = total p) (hz : ‖z‖ ≤ ‖p‖) (hre : |z.re| ≤ r) :
      ‖z‖ ≤ r + (‖total p‖ + ‖p‖ + 10) / 3 := by
    have hsin : Complex.sin z = total p - z := by
      unfold f at h
      linear_combination h
    have hbound : ‖Complex.sin z‖ ≤ ‖total p‖ + ‖z‖ := by
      rw [hsin]
      exact norm_sub_le _ _
    linarith [Complex.norm_le_abs_re_add_abs_im z, sin_growth z]
  rw [maxAbsRe, max_le_iff, max_le_iff] at hr
  have hbound : ‖p‖ ≤ r + (‖total p‖ + ‖p‖ + 10) / 3 :=
    norm_prod_le_iff.mpr ⟨hcoord _ hp.1 hn₁ hr.1,
      norm_prod_le_iff.mpr ⟨hcoord _ hp.2.1 hn₂ hr.2.1, hcoord _ hp.2.2 hn₃ hr.2.2⟩⟩
  linarith

-- On either boundary of the strip, the real part of sine vanishes.
private lemma re_lt_of_mem_strip {z : ℂ} {a r : ℝ} (h : (f z).re = a)
    (ha : |a| < r) (hr : Real.sin r = 0) (hz : |z.re| ≤ r) : |z.re| < r := by
  refine lt_of_le_of_ne hz ?_
  intro he
  have hsin : Real.sin z.re = 0 := by
    rw [← abs_of_pos ((abs_nonneg a).trans_lt ha)] at he
    rcases abs_eq_abs.mp he with h₁ | h₂
    · rwa [h₁]
    · rw [h₂, Real.sin_neg, hr, neg_zero]
  have hre : (f z).re = z.re := by
    rw [f, Complex.add_re, Complex.sin_eq]
    simp [Complex.mul_re, ← Complex.ofReal_sin, hsin]
  rw [hre] at h
  rw [← h] at ha
  exact ha.ne he

-- An accumulation point of maximal imaginary parameter in the strip would
-- have a local curve along which that parameter can be increased.
private lemma no_accumulation (p : Triple) : p ∉ derivedSet V := by
  intro hp
  let a := (total p).re
  obtain ⟨n, hn⟩ := exists_nat_gt (max |a| (maxAbsRe p) / Real.pi)
  let r : ℝ := n * Real.pi
  have hlarge : max |a| (maxAbsRe p) < r := (div_lt_iff₀ Real.pi_pos).mp hn
  have ha : |a| < r := (le_max_left _ _).trans_lt hlarge
  have hpStrip : maxAbsRe p < r := (le_max_right _ _).trans_lt hlarge
  have hsin : Real.sin r = 0 := Real.sin_nat_mul_pi n
  let K : Set Triple := derivedSet V ∩ {q | (total q).re = a} ∩ {q | maxAbsRe q ≤ r}
  have hclosed : IsClosed K :=
    ((isClosed_derivedSet V).inter
      (isClosed_eq (Complex.continuous_re.comp continuous_total) continuous_const)).inter
        (isClosed_le continuous_maxAbsRe continuous_const)
  have hcompact : IsCompact K :=
    (isCompact_closedBall (0 : Triple) (6 * r + 20)).of_isClosed_subset hclosed (by
      rintro q ⟨⟨hq, -⟩, hqw⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_maxAbsRe (derived_subset hq) hqw)
  obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn ⟨p, ⟨hp, rfl⟩, hpStrip.le⟩
    (Complex.continuous_im.comp continuous_total).continuousOn
  obtain ⟨⟨hqd, hqa⟩, hqw⟩ := hq
  obtain ⟨hq₁, hq₂, hq₃⟩ := derived_subset hqd
  have hstrict : maxAbsRe q < r := by
    have hle : |q.1.re| ≤ r ∧ |q.2.1.re| ≤ r ∧ |q.2.2.re| ≤ r := by
      simpa only [maxAbsRe, max_le_iff] using (show maxAbsRe q ≤ r from hqw)
    rw [maxAbsRe, max_lt_iff, max_lt_iff]
    exact ⟨re_lt_of_mem_strip ((congrArg Complex.re hq₁).trans hqa) ha hsin hle.1,
      re_lt_of_mem_strip ((congrArg Complex.re hq₂).trans hqa) ha hsin hle.2.1,
      re_lt_of_mem_strip ((congrArg Complex.re hq₃).trans hqa) ha hsin hle.2.2⟩
  obtain ⟨g, hgc, hg₀, hg⟩ := local_curve hqd
  have hstrip : ∀ᶠ s in 𝓝 (total q), maxAbsRe (g s) < r :=
    (continuous_maxAbsRe.continuousAt.comp hgc).tendsto.eventually
      (gt_mem_nhds (show maxAbsRe (g (total q)) < r by rwa [hg₀]))
  let line : ℝ → ℂ := fun t => total q + (t : ℂ) * Complex.I
  have hline : Tendsto line (𝓝 0) (𝓝 (total q)) := by
    have hc : Continuous line := by unfold line; fun_prop
    simpa [line] using (hc.continuousAt (x := 0)).tendsto
  obtain ⟨t, ht, ⟨htd, hts⟩, htw⟩ := (hline.eventually (hg.and hstrip)).exists_gt
  have htr : (total (g (line t))).re = a := by
    rw [hts]
    simpa [line] using hqa
  have hti : (total q).im < (total (g (line t))).im := by
    rw [hts]
    simpa [line] using ht
  exact hti.not_ge (hmax (show g (line t) ∈ K from ⟨⟨htd, htr⟩, htw.le⟩))

private def pairSums (p : Triple) : Triple :=
  (p.2.1 + p.2.2, p.1 + p.2.2, p.1 + p.2.1)

private lemma pairSums_injective : Function.Injective pairSums := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun t : Triple => t.2.1) h
  have h₃ := congrArg (fun t : Triple => t.2.2) h
  simp only [pairSums] at h₁ h₂ h₃
  exact Prod.ext (by linear_combination (h₂ + h₃ - h₁) / 2)
    (Prod.ext (by linear_combination (h₁ + h₃ - h₂) / 2)
      (by linear_combination (h₁ + h₂ - h₃) / 2))

private lemma discrete_pairSums_preimage : DiscreteTopology (pairSums ⁻¹' V) := by
  have hV : DiscreteTopology V := discreteTopology_of_noAccPts (fun p _ => no_accumulation p)
  have hc : Continuous pairSums := by unfold pairSums; fun_prop
  exact (isDiscrete_iff_discreteTopology.mpr hV).preimage hc.continuousOn pairSums_injective |>.1

private def original : Set Triple :=
  {p | Complex.sin (p.1 + p.2.1) = p.2.2 ∧
    Complex.sin (p.1 + p.2.2) = p.2.1 ∧ Complex.sin (p.2.1 + p.2.2) = p.1}

private lemma preimage_pairSums : pairSums ⁻¹' V = original := by
  ext p
  have ht : total (pairSums p) = p.1 + p.2.1 + p.2.2 := by
    unfold total pairSums
    ring
  change (f (p.2.1 + p.2.2) = total (pairSums p) ∧
    f (p.1 + p.2.2) = total (pairSums p) ∧ f (p.1 + p.2.1) = total (pairSums p)) ↔ _
  rw [ht]
  simp only [f]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linear_combination h₃, by linear_combination h₂, by linear_combination h₁⟩
  · rintro ⟨h₃, h₂, h₁⟩
    exact ⟨by linear_combination h₁, by linear_combination h₂, by linear_combination h₃⟩

end OMA.Mo511105

theorem OMA.solution : type_of% @OMA.S_mo_511105.main := by
  change DiscreteTopology Mo511105.original
  rw [← Mo511105.preimage_pairSums]
  exact Mo511105.discrete_pairSums_preimage
