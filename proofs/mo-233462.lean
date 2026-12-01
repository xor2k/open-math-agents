import OMAStatements.S_mo_233462

open MeasureTheory Filter Set
open scoped Topology

namespace OMA.Mo233462

open OMA.S_mo_233462

private noncomputable abbrev planeVolume : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

/-- The regular term is bounded by a negative power of the larger coordinate,
and hence by the same power of the separation as the diagonal term. -/
private lemma kernel_le {H K x y : ℝ} (ha : 0 ≤ 2 * H - 1) (hb : K - 2 ≤ 0)
    (hq : 2 * H * K - 2 ≤ 0) (hc : 0 ≤ 2 * H * K - 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    kernel H K (x, y) ≤ (2 * H * K) * |y - x| ^ (2 * H * K - 2) := by
  let m := max x y
  have hd : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hxy.symm)
  have hdm : |y - x| ≤ m := abs_le.mpr
    ⟨by linarith [le_max_left x y], by linarith [le_max_right x y]⟩
  have hm := hd.trans_le hdm
  have hmp : 0 < m ^ (2 * H) := Real.rpow_pos_of_pos hm _
  have hxyp : x * y ≤ m * m :=
    mul_le_mul (le_max_left x y) (le_max_right x y) hy hm.le
  have hsum : m ^ (2 * H) ≤ x ^ (2 * H) + y ^ (2 * H) := by
    rcases le_total x y with h | h
    · exact (congrArg (fun t : ℝ => t ^ (2 * H)) (max_eq_right h)).le.trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hx _))
    · exact (congrArg (fun t : ℝ => t ^ (2 * H)) (max_eq_left h)).le.trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hy _))
  have hregular :
      (x * y) ^ (2 * H - 1) * (x ^ (2 * H) + y ^ (2 * H)) ^ (K - 2)
        ≤ |y - x| ^ (2 * H * K - 2) := calc
    _ ≤ (m * m) ^ (2 * H - 1) * (m ^ (2 * H)) ^ (K - 2) :=
      mul_le_mul (Real.rpow_le_rpow (mul_nonneg hx hy) hxyp ha)
        (Real.rpow_le_rpow_of_nonpos hmp hsum hb)
        (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (mul_nonneg hm.le hm.le) _)
    _ = m ^ (2 * H * K - 2) := by
      rw [Real.mul_rpow hm.le hm.le, ← Real.rpow_mul hm.le,
        ← Real.rpow_add hm, ← Real.rpow_add hm]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hd hdm hq
  have hn : 0 ≤
      (x * y) ^ (2 * H - 1) * (x ^ (2 * H) + y ^ (2 * H)) ^ (K - 2) +
        (2 * H * K - 1) * |x - y| ^ (2 * H * K - 2) := by positivity
  unfold kernel
  dsimp only
  rw [abs_of_nonneg hn, abs_sub_comm x y]
  calc
    _ ≤ |y - x| ^ (2 * H * K - 2) + (2 * H * K - 1) * |y - x| ^ (2 * H * K - 2) :=
      add_le_add hregular le_rfl
    _ = _ := by ring

private lemma measurable_real_rpow (r : ℝ) : Measurable (fun x : ℝ => x ^ r) :=
  measurable_of_continuousOn_compl_singleton 0
    (continuousOn_id.rpow_const fun _ hx => Or.inl hx)

private lemma measurable_kernel (H K : ℝ) : Measurable (kernel H K) := by
  unfold kernel
  have hxy := (measurable_real_rpow (2 * H - 1)).comp (measurable_fst.mul measurable_snd)
  have hp := measurable_real_rpow (2 * H)
  have hsum := (measurable_real_rpow (K - 2)).comp
    ((hp.comp measurable_fst).add (hp.comp measurable_snd))
  have hdiff := (measurable_real_rpow (2 * H * K - 2)).comp
    ((measurable_fst.sub measurable_snd).abs)
  exact ((hxy.mul hsum).add (measurable_const.mul hdiff)).abs

/-- Only the part of the power within distance one can exceed one. -/
private noncomputable def singularPart (q : ℝ) : ℝ → ℝ :=
  (Metric.ball 0 1).indicator (fun x : ℝ => |x| ^ q)

private lemma singularPart_nonneg (q x : ℝ) : 0 ≤ singularPart q x :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) x

private lemma power_le_one_add_singularPart {q : ℝ} (hq : q ≤ 0) (x : ℝ) :
    |x| ^ q ≤ 1 + singularPart q x := by
  by_cases hx : x ∈ Metric.ball (0 : ℝ) 1
  · simp [singularPart, indicator_of_mem hx]
  · have hx' : 1 ≤ |x| := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    simpa [singularPart, indicator_of_notMem hx] using
      (Real.rpow_le_rpow_of_nonpos zero_lt_one hx' hq)

private lemma integrable_singularPart {q : ℝ} (hq : -1 < q) :
    Integrable (singularPart q) (volume : Measure ℝ) := by
  rw [singularPart, integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -q)
    (by simp) (by simpa using neg_lt_neg hq) ?_
    ((measurable_real_rpow q).comp measurable_id.abs).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    simp [Real.norm_eq_abs]

private lemma ae_off_diagonal : ∀ᵐ p ∂planeVolume, p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  exact (Measure.ae_prod_iff_ae_ae hm).2 <|
    ae_of_all _ fun x => (volume.ae_ne x).mono fun _ hy => hy.symm

/-- The mass of the weight and the mass of the truncated power bound the weighted integral. -/
private lemma weighted_kernel_bound
    {k : ℝ × ℝ → ℝ} {w : ℝ → ℝ} {T c q M : ℝ}
    (hk : Measurable k) (hk₀ : ∀ p, 0 ≤ k p)
    (hkBound : ∀ x y, 0 ≤ x → 0 ≤ y → x ≠ y → k (x, y) ≤ c * |y - x| ^ q)
    (hc : 0 ≤ c) (hq₀ : -1 < q) (hq₁ : q ≤ 0)
    (hw : Measurable w) (hwI : IntegrableOn w (Icc 0 T))
    (hwBounds : ∀ x ∈ Icc 0 T, 0 ≤ w x ∧ w x ≤ 1) (hM : (∫ x in Icc 0 T, w x) ≤ M) :
    IntegrableOn (fun p => w p.1 * w p.2 * k p) (square T) planeVolume ∧
      0 ≤ (∫ p in square T, w p.1 * w p.2 * k p ∂planeVolume) ∧
      (∫ p in square T, w p.1 * w p.2 * k p ∂planeVolume) ≤
        c * (M * M + M * ∫ d, singularPart q d) := by
  let u := (Icc 0 T).indicator w
  let A : ℝ × ℝ → ℝ := fun p => u p.1 * u p.2
  let B : ℝ × ℝ → ℝ := fun p => u p.1 * singularPart q (p.2 - p.1)
  let F : ℝ × ℝ → ℝ := fun p => w p.1 * w p.2 * k p
  let f := (square T).indicator F
  have hs : MeasurableSet (square T) := measurableSet_Icc.prod measurableSet_Icc
  have hu : Integrable u := (integrable_indicator_iff measurableSet_Icc).2 hwI
  have hu₀ : ∀ x, 0 ≤ u x := indicator_nonneg fun x hx => (hwBounds x hx).1
  have hA : Integrable A planeVolume := hu.mul_prod hu
  have hShear : MeasurePreserving (MeasurableEquiv.shearSubRight ℝ) planeVolume planeVolume :=
    measurePreserving_prod_sub volume volume
  have hB : Integrable B planeVolume :=
    hShear.integrable_comp_of_integrable (hu.mul_prod (integrable_singularPart hq₀))
  have hmajor := (hA.add hB).const_mul c
  have hf₀ : ∀ p, 0 ≤ f p := indicator_nonneg fun p hp =>
    mul_nonneg (mul_nonneg (hwBounds p.1 hp.1).1 (hwBounds p.2 hp.2).1) (hk₀ p)
  have hle : f ≤ᵐ[planeVolume] (fun p => c * (A p + B p)) := by
    filter_upwards [ae_off_diagonal] with p hdiff
    by_cases hp : p ∈ square T
    · have hpx : p.1 ∈ Icc 0 T := hp.1
      have hpy : p.2 ∈ Icc 0 T := hp.2
      have hx₀ := (hwBounds p.1 hpx).1
      have hy₀ := (hwBounds p.2 hpy).1
      simp only [f, F, u, A, B, indicator_of_mem hp, indicator_of_mem hpx, indicator_of_mem hpy]
      calc
        _ ≤ (w p.1 * w p.2) * (c * |p.2 - p.1| ^ q) :=
          mul_le_mul_of_nonneg_left (hkBound _ _ hpx.1 hpy.1 hdiff) (mul_nonneg hx₀ hy₀)
        _ ≤ (w p.1 * w p.2) * (c * (1 + singularPart q (p.2 - p.1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (power_le_one_add_singularPart hq₁ _) hc)
            (mul_nonneg hx₀ hy₀)
        _ = c * (w p.1 * w p.2 + w p.1 * (w p.2 * singularPart q (p.2 - p.1))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (singularPart_nonneg q _) (hwBounds p.2 hpy).2) hx₀)) hc
    · change (square T).indicator F p ≤ _
      rw [indicator_of_notMem hp]
      exact mul_nonneg hc
        (add_nonneg (mul_nonneg (hu₀ _) (hu₀ _))
          (mul_nonneg (hu₀ _) (singularPart_nonneg q _)))
  have hFm : Measurable F :=
    ((hw.comp measurable_fst).mul (hw.comp measurable_snd)).mul hk
  have hf : Integrable f planeVolume :=
    hmajor.mono' (hFm.indicator hs).aestronglyMeasurable <|
      hle.mono fun p hp => by rwa [Real.norm_eq_abs, abs_of_nonneg (hf₀ p)]
  have hAint : (∫ p, A p ∂planeVolume) = (∫ x, u x) * (∫ x, u x) :=
    integral_prod_mul u u
  have hBint : (∫ p, B p ∂planeVolume) = (∫ x, u x) * (∫ d, singularPart q d) :=
    (hShear.integral_comp' (fun p => u p.1 * singularPart q p.2)).trans
      (integral_prod_mul u (singularPart q))
  have huUpper : (∫ x, u x) ≤ M := by
    simpa only [u, integral_indicator measurableSet_Icc] using hM
  have huNonneg : 0 ≤ ∫ x, u x := integral_nonneg hu₀
  have hSingNonneg : 0 ≤ ∫ d, singularPart q d := integral_nonneg (singularPart_nonneg q)
  change IntegrableOn F (square T) planeVolume ∧
    0 ≤ (∫ p in square T, F p ∂planeVolume) ∧
    (∫ p in square T, F p ∂planeVolume) ≤ _
  refine ⟨(integrable_indicator_iff hs).1 hf, ?_⟩
  rw [← integral_indicator hs]
  refine ⟨integral_nonneg hf₀, ?_⟩
  calc
    (∫ p, f p ∂planeVolume) ≤ ∫ p, c * (A p + B p) ∂planeVolume :=
      integral_mono_ae hf hmajor hle
    _ = c * ((∫ x, u x) * (∫ x, u x) + (∫ x, u x) * ∫ d, singularPart q d) := by
      rw [integral_const_mul, integral_add hA hB, hAint, hBint]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul huUpper huUpper huNonneg (huNonneg.trans huUpper))
      (mul_le_mul_of_nonneg_right huUpper hSingNonneg)) hc

/-- Reflecting the interval exchanges the two exponential weights. -/
private lemma exponential_weight_integrals {θ T : ℝ} (hθ : 0 < θ) (hT : 0 ≤ T) :
    (∫ x in Icc 0 T, Real.exp (θ * (x - T))) ≤ θ⁻¹ ∧
    (∫ x in Icc 0 T, Real.exp (-θ * x)) ≤ θ⁻¹ := by
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have hreflect :
      (∫ x in 0..T, Real.exp (θ * (x - T))) = ∫ x in 0..T, Real.exp (-θ * x) := calc
    _ = ∫ x in 0..T, (fun y : ℝ => Real.exp (-θ * y)) (T - x) := by
      congr 1
      funext x
      congr 1
      ring
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left (fun x => Real.exp (-θ * x)) T,
        sub_self, sub_zero]
  have hcalc :
      (∫ x in 0..T, Real.exp (-θ * x)) = θ⁻¹ * (1 - Real.exp (-θ * T)) := by
    rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hθ.ne'),
      integral_exp, mul_zero, Real.exp_zero, inv_neg, smul_eq_mul]
    ring
  rw [hreflect, hcalc, and_self]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (sub_le_self 1 (Real.exp_pos (-θ * T)).le) (inv_nonneg.mpr hθ.le)

private lemma integrand_factor (H K θ T : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    integrand H K θ z =
      Real.exp (2 * θ * T) *
        ((Real.exp (θ * (z.1.1 - T)) * Real.exp (θ * (z.1.2 - T)) * kernel H K z.1) *
          (Real.exp (-θ * z.2.1) * Real.exp (-θ * z.2.2) * kernel H K z.2)) := by
  have hexp :
      Real.exp (θ * (z.1.1 - z.2.1)) * Real.exp (θ * (z.1.2 - z.2.2)) =
        Real.exp (2 * θ * T) *
          ((Real.exp (θ * (z.1.1 - T)) * Real.exp (θ * (z.1.2 - T))) *
            (Real.exp (-θ * z.2.1) * Real.exp (-θ * z.2.2))) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  unfold integrand
  rw [hexp]
  ring

end OMA.Mo233462

open OMA.S_mo_233462 OMA.Mo233462 in
theorem OMA.solution : type_of% @OMA.S_mo_233462.main := by
  intro H K θ σ C hH hH₁ hK hK₁ hHK hθ
  have hProdLe : 2 * H * K ≤ 2 * H := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hK₁.le (show 0 ≤ 2 * H by positivity)
  have ha : 0 ≤ 2 * H - 1 := by linarith
  have hb : K - 2 ≤ 0 := by linarith
  have hq₀ : -1 < 2 * H * K - 2 := by linarith
  have hq₁ : 2 * H * K - 2 ≤ 0 := by linarith
  have hc : 0 ≤ 2 * H * K := by positivity
  have hd : 0 ≤ 2 * H * K - 1 := by linarith
  let B : ℝ := (2 * H * K) *
    (θ⁻¹ * θ⁻¹ + θ⁻¹ * ∫ d, singularPart (2 * H * K - 2) d)
  let D : ℝ := σ ^ 4 * C ^ 2 / 4 * (B * B)
  have hbounds (T : ℝ) (hT : 0 < T) :
      IntegrableOn (integrand H K θ) (square T ×ˢ square T) (planeVolume.prod planeVolume) ∧
        0 ≤ integralValue H K θ σ C T ∧
        integralValue H K θ σ C T ≤ D * T ^ (-(4 * H * K)) := by
    let w₁ : ℝ → ℝ := fun x => Real.exp (θ * (x - T))
    let w₂ : ℝ → ℝ := fun x => Real.exp (-θ * x)
    let f : ℝ × ℝ → ℝ := fun p => w₁ p.1 * w₁ p.2 * kernel H K p
    let g : ℝ × ℝ → ℝ := fun p => w₂ p.1 * w₂ p.2 * kernel H K p
    have weightedBound (w : ℝ → ℝ) (hw : Continuous w) :=
      weighted_kernel_bound (w := w) (T := T) (c := 2 * H * K)
        (q := 2 * H * K - 2) (M := θ⁻¹)
        (measurable_kernel H K) (fun _ => abs_nonneg _) (fun _ _ => kernel_le ha hb hq₁ hd)
        hc hq₀ hq₁ hw.measurable hw.integrableOn_Icc
    have hw₁ (x : ℝ) (hx : x ∈ Icc 0 T) : 0 ≤ w₁ x ∧ w₁ x ≤ 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hθ.le (sub_nonpos.mpr hx.2))⟩
    have hw₂ (x : ℝ) (hx : x ∈ Icc 0 T) : 0 ≤ w₂ x ∧ w₂ x ≤ 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hx.1)⟩
    obtain ⟨hI₁, hI₂⟩ := exponential_weight_integrals hθ hT.le
    obtain ⟨hf, hf₀, hfB⟩ := weightedBound w₁ (by unfold w₁; fun_prop) hw₁ hI₁
    obtain ⟨hg, hg₀, hgB⟩ := weightedBound w₂ (by unfold w₂; fun_prop) hw₂ hI₂
    have hfactor :
        integrand H K θ = fun z => Real.exp (2 * θ * T) * (f z.1 * g z.2) := by
      funext z
      exact integrand_factor H K θ T z
    refine ⟨?_, ?_⟩
    · rw [hfactor, IntegrableOn, ← Measure.prod_restrict]
      exact (Integrable.mul_prod hf hg).const_mul _
    have hvalue : integralValue H K θ σ C T =
        (σ ^ 4 * C ^ 2 / 4 * T ^ (-(4 * H * K))) *
          ((∫ p in square T, f p ∂planeVolume) * (∫ p in square T, g p ∂planeVolume)) := by
      unfold integralValue
      rw [hfactor, integral_const_mul, setIntegral_prod_mul, Real.rpow_neg hT.le]
      have hPow := (Real.rpow_pos_of_pos hT (4 * H * K)).ne'
      field_simp [Real.exp_ne_zero, hPow]
    have hcoeff : 0 ≤ σ ^ 4 * C ^ 2 / 4 * T ^ (-(4 * H * K)) := by positivity
    refine ⟨?_, ?_⟩
    · rw [hvalue]
      exact mul_nonneg hcoeff (mul_nonneg hf₀ hg₀)
    calc
      _ = _ := hvalue
      _ ≤ (σ ^ 4 * C ^ 2 / 4 * T ^ (-(4 * H * K))) * (B * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hfB hgB hg₀ (hf₀.trans hfB)) hcoeff
      _ = _ := by unfold D; ring
  refine ⟨fun T hT => (hbounds T hT).1, 0, ?_⟩
  have hpow : 0 < 4 * H * K := by positivity
  have hlim : Tendsto (fun T : ℝ => D * T ^ (-(4 * H * K))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hpow).const_mul D
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using (hbounds T hT).2.1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using (hbounds T hT).2.2
