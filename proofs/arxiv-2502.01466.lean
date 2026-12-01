import OMAStatements.S_arxiv_2502_01466

open MeasureTheory Set Function
open scoped ENNReal
open OMA.S_arxiv_2502_01466

namespace OMA.ArXiv250201466

private noncomputable def ellipseValue (a b : ℝ) (p : Plane) : ℝ :=
  (p.1 / a) ^ 2 + (p.2 / b) ^ 2

private def ellipse (a b : ℝ) : Set Plane :=
  {p | ellipseValue a b p < 1}

private theorem ellipse_outer (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ellipse a b ⊆ Ioo (-a) a ×ˢ Ioo (-b) b := by
  intro p hp
  change (p.1 / a) ^ 2 + (p.2 / b) ^ 2 < 1 at hp
  have coord (x r : ℝ) (hr : 0 < r) (hx : (x / r) ^ 2 < 1) :
      x ∈ Ioo (-r) r := by
    have h : |x / r| < 1 := by
      simpa using sq_lt_sq.mp (by simpa using hx : (x / r) ^ 2 < (1 : ℝ) ^ 2)
    rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr, one_mul] at h
    exact abs_lt.mp h
  exact ⟨coord _ _ ha (by nlinarith [sq_nonneg (p.2 / b)]),
    coord _ _ hb (by nlinarith [sq_nonneg (p.1 / a)])⟩

private theorem ellipse_inner (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Ioo (-(a / 2)) (a / 2) ×ˢ Ioo (-(b / 2)) (b / 2) ⊆ ellipse a b := by
  intro p hp
  have coord (x r : ℝ) (hr : 0 < r) (hx : x ∈ Ioo (-(r / 2)) (r / 2)) :
      (x / r) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    apply sq_lt_sq.mpr
    rw [abs_div, abs_of_pos hr, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      div_lt_iff₀ hr]
    exact (abs_lt.mpr hx).trans_eq (by ring)
  change (p.1 / a) ^ 2 + (p.2 / b) ^ 2 < 1
  linarith [coord _ _ ha hp.1, coord _ _ hb hp.2]

private theorem ellipse_analytic (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    AnalyticRegion (ellipse a b) := by
  have hc : Continuous (ellipseValue a b) := by unfold ellipseValue; fun_prop
  have ho : IsOpen (ellipse a b) := isOpen_lt hc continuous_const
  have hconv : Convex ℝ (ellipse a b) := by
    intro x hx y hy s t hs ht hst
    change ellipseValue a b (s • x + t • y) < 1
    have hsq : ConvexOn ℝ univ (fun z : ℝ => z ^ 2) :=
      Even.convexOn_pow (by decide : Even (2 : ℕ))
    have coord (u v r : ℝ) :
        ((s * u + t * v) / r) ^ 2 ≤ s * (u / r) ^ 2 + t * (v / r) ^ 2 := by
      simpa only [add_div, mul_div_assoc, smul_eq_mul] using
        hsq.2 (mem_univ (u / r)) (mem_univ (v / r)) hs ht hst
    calc
      ellipseValue a b (s • x + t • y) ≤
          s * ellipseValue a b x + t * ellipseValue a b y := by
        change ((s * x.1 + t * y.1) / a) ^ 2 + ((s * x.2 + t * y.2) / b) ^ 2 ≤ _
        unfold ellipseValue
        linarith only [coord x.1 y.1 a, coord x.2 y.2 b]
      _ < 1 := by
        change ellipseValue a b x < 1 at hx
        change ellipseValue a b y < 1 at hy
        rcases lt_or_eq_of_le hs with hs' | hs'
        · nlinarith only [mul_pos hs' (sub_pos.mpr hx), mul_nonneg ht (sub_nonneg.mpr hy.le), hst]
        · subst s
          have ht' : t = 1 := by simpa using hst
          subst t
          simpa using hy
  have hbounded (r : ℝ) : Bornology.IsBounded (Ioo (-r) r) :=
    isCompact_Icc.isBounded.subset Ioo_subset_Icc_self
  refine ⟨ho, ((hbounded a).prod (hbounded b)).subset
    (ellipse_outer a b ha hb), hconv.isConnected ⟨0, ?_⟩, ?_⟩
  · norm_num [ellipse, ellipseValue]
  · intro p hp
    rw [ho.frontier_eq] at hp
    have hclosed : closure (ellipse a b) ⊆ {p | ellipseValue a b p ≤ 1} :=
      closure_minimal (fun q hq => show ellipseValue a b q ≤ 1 from
        le_of_lt (show ellipseValue a b q < 1 from hq)) (isClosed_le hc continuous_const)
    have hzero : ellipseValue a b p = 1 :=
      le_antisymm (hclosed hp.1) (le_of_not_gt hp.2)
    let g : Plane → ℝ := fun q => ellipseValue a b q - 1
    refine ⟨univ, isOpen_univ, mem_univ p, g, ?_, ?_, ?_⟩
    · intro q _
      unfold g ellipseValue
      simp only [div_eq_mul_inv]
      have h₁ : AnalyticAt ℝ (fun x : Plane => x.1) q :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt q
      have h₂ : AnalyticAt ℝ (fun x : Plane => x.2) q :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt q
      exact (((h₁.mul analyticAt_const).pow 2).add
        ((h₂.mul analyticAt_const).pow 2)).sub analyticAt_const
    · have h₁ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul_const a⁻¹).pow 2
      have h₂ := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul_const b⁻¹).pow 2
      have hd := ((h₁.add h₂).sub_const 1).fderiv
      simp only [Pi.add_apply, ← div_eq_mul_inv] at hd
      change fderiv ℝ g p = _ at hd
      have he : fderiv ℝ g p p = 2 := by
        rw [hd]
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, Nat.succ_sub_succ_eq_sub,
          Nat.sub_zero, pow_one, nsmul_eq_mul, Nat.cast_ofNat, div_eq_mul_inv]
        unfold ellipseValue at hzero
        simp only [div_eq_mul_inv] at hzero
        nlinarith only [hzero]
      intro h
      rw [h, zero_apply] at he
      norm_num at he
    · ext q
      simp only [mem_inter_iff, mem_univ, and_true, ellipse, mem_ofPred_eq, g, sub_neg]

private theorem compact_sq {X : Type*} [TopologicalSpace X] {u : X → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (fun x => u x ^ 2) :=
  hu.comp_left (g := fun r : ℝ => r ^ 2) (by simp)

/-- Integrating the derivative of `k * u^2` on a half-line gives a pointwise energy bound. -/
private theorem line_bound {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hu₀ : HasCompactSupport u) (k x : ℝ) :
    k * u x ^ 2 ≤ ∫ t, (deriv u t) ^ 2 + k ^ 2 * u t ^ 2 := by
  let v : ℝ → ℝ := fun t => k * u t ^ 2
  let w : ℝ → ℝ := fun t => (deriv u t) ^ 2 + k ^ 2 * u t ^ 2
  have hv : ContDiff ℝ 1 v := by unfold v; fun_prop
  have hv₀ : HasCompactSupport v := (compact_sq hu₀).mul_left (f := fun _ => k)
  have hdi : Integrable (deriv v) :=
    (hv.continuous_deriv le_rfl).integrable_of_hasCompactSupport hv₀.deriv
  have hwi : Integrable w :=
    ((hu.continuous_deriv le_rfl).pow 2 |>.integrable_of_hasCompactSupport
      (compact_sq hu₀.deriv)).add
        ((hu.continuous.pow 2).integrable_of_hasCompactSupport (compact_sq hu₀) |>.const_mul _)
  have hle (t : ℝ) : deriv v t ≤ w t := by
    have hd := (((hu.differentiable one_ne_zero t).hasDerivAt.pow 2).const_mul k).deriv
    change deriv v t ≤ (deriv u t) ^ 2 + k ^ 2 * u t ^ 2
    rw [show deriv v t = _ from hd]
    norm_num
    nlinarith only [sq_nonneg (deriv u t - k * u t)]
  calc
    k * u x ^ 2 = ∫ t in Iic x, deriv v t :=
      (hv₀.integral_Iic_deriv_eq hv x).symm
    _ ≤ ∫ t in Iic x, w t :=
      integral_mono_ae hdi.integrableOn hwi.integrableOn (Filter.Eventually.of_forall hle)
    _ ≤ ∫ t, w t := integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun t => by unfold w; positivity)) hwi

private theorem integrable_partial_sq {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (hf₀ : HasCompactSupport f) (v : Plane) :
    Integrable (fun p => (fderiv ℝ f p v) ^ 2) := by
  have hc : Continuous (fun p => fderiv ℝ f p v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (hc.pow 2).integrable_of_hasCompactSupport
    (compact_sq (hf₀.fderiv_apply (𝕜 := ℝ) v))

/-- Integrating the pointwise bound over a strip of width `1 / (2 * k)` controls its mass. -/
private theorem strip_subcritical (D : Set Plane) (k : ℝ) (hk : 0 < k)
    (hD : D ⊆ Ioo (-(4 * k)⁻¹) (4 * k)⁻¹ ×ˢ (univ : Set ℝ)) :
    IsSubcritical D k := by
  intro f hf hf₀
  let a : ℝ := (4 * k)⁻¹
  let I : Set ℝ := Ioo (-a) a
  let F : Plane → ℝ := fun p => f p ^ 2
  let G : Plane → ℝ := fun p => (fderiv ℝ f p (1, 0)) ^ 2 + k ^ 2 * F p
  have hF : Integrable F := (hf.continuous.pow 2).integrable_of_hasCompactSupport (compact_sq hf₀)
  have hX := integrable_partial_sq hf hf₀ (1, 0)
  have hY := integrable_partial_sq hf hf₀ (0, 1)
  have hG : Integrable G := hX.add (hF.const_mul _)
  have hline (x y : ℝ) : k * F (x, y) ≤ ∫ t : ℝ, G (t, y) := by
    let u : ℝ → ℝ := fun t => f (t, y)
    have hslice : ContDiff ℝ 1 (fun t : ℝ => (t, y)) := by fun_prop
    have hu : ContDiff ℝ 1 u := hf.comp hslice
    have hiso : Isometry (fun t : ℝ => (t, y)) :=
      Isometry.of_dist_eq fun _ _ => dist_prod_same_right
    have hu₀ : HasCompactSupport u := hf₀.comp_isClosedEmbedding hiso.isClosedEmbedding
    have hd (t : ℝ) : deriv u t = fderiv ℝ f (t, y) (1, 0) := by
      exact (((hf.differentiable one_ne_zero (t, y)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
    simpa only [F, G, hd, u] using line_bound hu hu₀ k x
  have hμ : (volume : Measure Plane).restrict (I ×ˢ univ) =
      ((volume : Measure ℝ).restrict I).prod volume :=
    (Measure.restrict_prod_eq_prod_univ I).symm
  have hFI : Integrable (fun p => k * F p) (((volume : Measure ℝ).restrict I).prod volume) := by
    rw [← hμ]
    exact (hF.const_mul k).integrableOn
  have hinner : ∀ᵐ y : ℝ ∂volume,
      (∫ x in I, k * F (x, y)) ≤ (2 * a) * (∫ x : ℝ, G (x, y)) := by
    filter_upwards [hFI.prod_left_ae] with y hy
    calc
      (∫ x in I, k * F (x, y)) ≤ ∫ _ in I, (∫ t : ℝ, G (t, y)) :=
        integral_mono_ae hy (integrable_const _) (Filter.Eventually.of_forall fun x => hline x y)
      _ = _ := by
        have ha : 0 < a := by dsimp [a]; positivity
        rw [setIntegral_const]
        simp only [I, measureReal_def, Real.volume_Ioo, sub_neg_eq_add, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (by positivity), two_mul]
  have hstrip : k * (∫ p in I ×ˢ univ, F p) ≤ (2 * a) * (∫ p, G p) := by
    change _ ≤ (2 * a) * (∫ p, G p ∂(volume : Measure ℝ).prod volume)
    rw [← integral_const_mul, hμ, integral_prod_symm _ hFI,
      integral_prod_symm G hG, ← integral_const_mul]
    exact integral_mono_ae hFI.integral_prod_right (hG.integral_prod_right.const_mul _) hinner
  have hmass : (∫ p in D, F p) ≤ ∫ p in I ×ˢ univ, F p :=
    setIntegral_mono_set hF.integrableOn
      (Filter.Eventually.of_forall fun p => sq_nonneg (f p)) (Filter.Eventually.of_forall hD)
  have hmass' := (mul_le_mul_of_nonneg_left hmass hk.le).trans hstrip
  have hcoef : 2 * k * (2 * a) = 1 := by
    dsimp [a]
    field_simp
    ring
  have hbound : 2 * k ^ 2 * (∫ p in D, F p) ≤ ∫ p, G p := by
    calc
      _ = (2 * k) * (k * (∫ p in D, F p)) := by ring
      _ ≤ (2 * k) * ((2 * a) * (∫ p, G p)) :=
        mul_le_mul_of_nonneg_left hmass' (by positivity)
      _ = _ := by rw [← mul_assoc, hcoef, one_mul]
  have hsplit : (∫ p, energyDensity f p) + k ^ 2 * (∫ p, F p) =
      (∫ p, G p) + ∫ p, (fderiv ℝ f p (0, 1)) ^ 2 := by
    unfold energyDensity G
    rw [integral_add hX hY, integral_add hX (hF.const_mul _), integral_const_mul]
    ring
  have hy : 0 ≤ ∫ p, (fderiv ℝ f p (0, 1)) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  change 0 ≤ (∫ p, energyDensity f p) + k ^ 2 * ((∫ p, F p) - 2 * (∫ p in D, F p))
  nlinarith only [hbound, hsplit, hy]

private theorem disk_not_subcritical : ∃ k : ℝ, 0 < k ∧ ¬ IsSubcritical (ellipse 1 1) k := by
  let b : ContDiffBump (0 : Plane) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let f : Plane → ℝ := b
  have hf : ContDiff ℝ 1 f := b.contDiff
  have hf₀ : HasCompactSupport f := b.hasCompactSupport
  have hs : support f ⊆ ellipse 1 1 := by
    change support (b : Plane → ℝ) ⊆ ellipse 1 1
    rw [b.support_eq]
    intro p hp
    apply ellipse_inner 1 1 (by norm_num) (by norm_num)
    have hnorm : ‖p‖ < 1 / 2 := by
      simpa [Metric.mem_ball, b] using hp
    exact ⟨abs_lt.mp (by simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans_lt hnorm),
      abs_lt.mp (by simpa only [Real.norm_eq_abs] using (norm_snd_le p).trans_lt hnorm)⟩
  let m : ℝ := ∫ p, f p ^ 2
  let e : ℝ := ∫ p, energyDensity f p
  have hcenter : f 0 = 1 :=
    b.one_of_mem_closedBall (by simp [Metric.mem_closedBall, b])
  have hm : 0 < m :=
    integral_pos_of_integrable_nonneg_nonzero (x := (0 : Plane)) (hf.continuous.pow 2)
      ((hf.continuous.pow 2).integrable_of_hasCompactSupport (compact_sq hf₀))
      (fun p => sq_nonneg (f p)) (by simp [hcenter])
  have he : 0 ≤ e := integral_nonneg fun p => by unfold energyDensity; positivity
  have hmass : (∫ p in ellipse 1 1, f p ^ 2) = m := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have hz : f p = 0 := notMem_support.mp (fun h => hp (hs h))
    simp [hz]
  let k := e / m + 1
  have hk : 1 ≤ k := by
    dsimp [k]
    linarith only [div_nonneg he hm.le]
  refine ⟨k, by linarith only [hk], fun h => ?_⟩
  have hkm : k * m = e + m := by
    dsimp [k]
    rw [add_mul, div_mul_cancel₀ _ hm.ne', one_mul]
  have hkk : k * m ≤ k ^ 2 * m := by
    nlinarith only [mul_nonneg (show 0 ≤ k * m by positivity)
      (show 0 ≤ k - 1 by linarith only [hk])]
  have hq := h f hf hf₀
  unfold quadraticForm at hq
  rw [hmass] at hq
  change 0 ≤ e + k ^ 2 * (m - 2 * m) at hq
  nlinarith only [hq, hm, hkm, hkk]

private theorem rectangle_volume (a b : ℝ) (ha : 0 ≤ a) :
    volume (Ioo (-a) a ×ˢ Ioo (-b) b) = ENNReal.ofReal ((2 * a) * (2 * b)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.ofReal_mul (by positivity)]
  simp only [sub_neg_eq_add, two_mul]

end OMA.ArXiv250201466

open OMA.ArXiv250201466

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_01466.main) := by
  intro h
  obtain ⟨k, hk, hsmall⟩ := disk_not_subcritical
  let a : ℝ := (4 * k)⁻¹
  let b : ℝ := 5 / a
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a * b = 5 := by dsimp [b]; field_simp
  have hvolume₁ : volume (ellipse 1 1) ≤ ENNReal.ofReal 4 := by
    have hupper := measure_mono (μ := volume) (ellipse_outer 1 1 (by norm_num) (by norm_num))
    rw [rectangle_volume 1 1 (by norm_num)] at hupper
    norm_num at hupper ⊢
    exact hupper
  have hvolume₂ : ENNReal.ofReal 5 ≤ volume (ellipse a b) := by
    have hlower := measure_mono (μ := volume) (ellipse_inner a b ha hb)
    rw [rectangle_volume (a / 2) (b / 2) (by positivity)] at hlower
    have heq : (2 * (a / 2)) * (2 * (b / 2)) = 5 := by
      calc
        _ = a * b := by ring
        _ = 5 := hab
    rwa [heq] at hlower
  have hvolume : volume (ellipse 1 1) < volume (ellipse a b) :=
    hvolume₁.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
      (by norm_num : (4 : ℝ) < 5) |>.trans_le hvolume₂)
  apply hsmall
  apply h (ellipse 1 1) (ellipse a b) (ellipse_analytic 1 1 (by norm_num) (by norm_num))
    (ellipse_analytic a b ha hb) hvolume k hk
  apply strip_subcritical (ellipse a b) k hk
  intro p hp
  exact ⟨(ellipse_outer a b ha hb hp).1, mem_univ _⟩
