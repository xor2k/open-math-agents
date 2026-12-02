import OMAStatements.S_mo_199540

/-!
For MathOverflow 199540, the second moment of the centered occupation integral reduces to a
triangular time integral. The Cesàro hypothesis is the covariance decay obtained from Corollary 80
of Julian Newman's notes, *Ergodic Theory for Semigroups of Markov Kernels*.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

open OMA.S_mo_199540

noncomputable section

namespace OMA.OccupationAverages

private theorem integrable_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by
    simpa only [Real.norm_eq_abs] using hB x)

private theorem intervalIntegrable_bounded {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (a b : ℝ) : IntervalIntegrable f volume a b :=
  ⟨integrable_bounded hf hB, integrable_bounded hf hB⟩

private theorem norm_occupation_le {f : ℝ → ℝ} {M T : ℝ} (hT : 0 ≤ T)
    (hM : ∀ t, |f t| ≤ M) : |occupation T f| ≤ M * T := by
  simpa only [occupation, ← intervalIntegral.integral_of_le hT, Real.norm_eq_abs,
    sub_zero, abs_of_nonneg hT] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := M)
      (f := f) fun t _ => by simpa only [Real.norm_eq_abs] using hM t)

private theorem measurable_occupation_sections {Ω : Type*} [MeasurableSpace Ω]
    {d : ℝ × Ω → ℝ} (hd : Measurable d) (T : ℝ) :
    Measurable (fun ω => occupation T (fun s => d (s, ω))) :=
  (hd.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 T))).measurable

private theorem measurable_occupation {c : ℝ → ℝ} (hc : Measurable c) :
    Measurable (fun t => occupation t c) := by
  let S : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ z.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have h := ((hc.comp measurable_snd).indicator hS).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))
  have heq : (fun t => ∫ s : ℝ, S.indicator (c ∘ Prod.snd) (t, s)) =
      fun t => occupation t c := by
    funext t
    rw [occupation, ← integral_indicator measurableSet_Ioc]
    simp only [Set.indicator, S, mem_ofPred_eq, mem_Ioc, Function.comp_apply]
  rw [← heq]
  exact h.measurable

private theorem abs_mul_le_sq {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |x * y| ≤ M ^ 2 := by
  rw [abs_mul, pow_two]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Fubini expresses the second moment of a time integral through two-time product expectations. -/
private theorem occupation_secondMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℝ × Ω → ℝ} (hd : Measurable d) {M : ℝ}
    (hM : ∀ z, |d z| ≤ M) (T : ℝ) :
    (∫ ω, occupation T (fun t => d (t, ω)) ^ 2 ∂μ) =
      ∫ s in Ioc 0 T, ∫ t in Ioc 0 T, ∫ ω, d (s, ω) * d (t, ω) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  let K : (ℝ × ℝ) × Ω → ℝ := fun z => d (z.1.1, z.2) * d (z.1.2, z.2)
  have hK : Measurable K := (hd.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (hd.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hb (z) : |K z| ≤ M ^ 2 := abs_mul_le_sq (hM _) (hM _)
  have hKi : Integrable K ((ν.prod ν).prod μ) := integrable_bounded hK hb
  change (∫ ω, (∫ s, d (s, ω) ∂ν) ^ 2 ∂μ) =
    ∫ s, ∫ t, ∫ ω, K ((s, t), ω) ∂μ ∂ν ∂ν
  calc
    _ = ∫ ω, ∫ st, K (st, ω) ∂(ν.prod ν) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by
        simpa only [pow_two, K] using
          (integral_prod_mul (μ := ν) (ν := ν) (fun s => d (s, ω)) (fun s => d (s, ω))).symm
    _ = ∫ st, ∫ ω, K (st, ω) ∂μ ∂(ν.prod ν) :=
      (integral_prod_symm K hKi).symm.trans (integral_prod K hKi)
    _ = _ := integral_prod _ hKi.integral_prod_left

private theorem integral_time_square {c : ℝ → ℝ} (hc : Measurable c) {B T : ℝ}
    (hB : ∀ t, |c t| ≤ B) :
    (∫ s in Ioc 0 T, ∫ t in Ioc 0 T, c |s - t|) =
      2 * occupation T (fun s => occupation s c) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  let L : ℝ × ℝ → ℝ := {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z => c (z.1 - z.2))
  have hL : Measurable L :=
    (hc.comp (measurable_fst.sub measurable_snd)).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have hLi : Integrable L (ν.prod ν) := integrable_bounded hL (fun z => by
    by_cases hz : z.2 ≤ z.1
    · simpa [L, hz] using hB (z.1 - z.2)
    · simpa [L, hz] using (abs_nonneg (c 0)).trans (hB 0))
  have htriangle (s : ℝ) (hs : s ∈ Ioc 0 T) :
      (∫ t, L (s, t) ∂ν) = occupation s c := by
    change (∫ t, (Iic s).indicator (fun t => c (s - t)) t ∂ν) = occupation s c
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have heq : Iic s ∩ Ioc 0 T = Ioc 0 s := by
      ext t
      exact ⟨fun ht => ⟨ht.2.1, ht.1⟩, fun ht => ⟨ht.2, ht.1, ht.2.trans hs.2⟩⟩
    rw [heq, occupation, ← intervalIntegral.integral_of_le hs.1.le, ← intervalIntegral.integral_of_le hs.1.le]
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have hsplit (s : ℝ) : ∀ᵐ t ∂ν, c |s - t| = L (s, t) + L (t, s) := by
    have hne : ∀ᵐ t ∂ν, t ≠ s := by simp [ae_iff]
    filter_upwards [hne] with t hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [L, hlt.le, not_le_of_gt hlt, abs_of_nonneg (sub_nonneg.mpr hlt.le)]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
      simp [L, hgt.le, not_le_of_gt hgt]
  change (∫ s, ∫ t, c |s - t| ∂ν ∂ν) = 2 * ∫ s, occupation s c ∂ν
  have hme : (∫ s, ∫ t, L (s, t) ∂ν ∂ν) = ∫ s, occupation s c ∂ν :=
    integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ htriangle))
  calc
    _ = ∫ s, ∫ t, L (s, t) + L (t, s) ∂ν ∂ν :=
      integral_congr_ae (ae_of_all _ fun s => integral_congr_ae (hsplit s))
    _ = (∫ s, ∫ t, L (s, t) ∂ν ∂ν) + (∫ s, ∫ t, L (t, s) ∂ν ∂ν) :=
      integral_integral_add hLi hLi.swap
    _ = _ := by
      rw [← integral_integral_swap (f := fun s t => L (s, t)) hLi, hme, two_mul]

private theorem covariance_formula (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℝ × Ω → ℝ) (hd : Measurable d) (M : ℝ)
    (_hM₀ : 0 ≤ M) (hM : ∀ z, |d z| ≤ M) (c : ℝ → ℝ) (hc : Measurable c)
    (B : ℝ) (_hB₀ : 0 ≤ B) (hB : ∀ t, |c t| ≤ B)
    (hCov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (∫ ω, d (s, ω) * d (t, ω) ∂μ) = c |s - t|)
    (T : ℝ) (_hT : 0 ≤ T) :
    (∫ ω, occupation T (fun t => d (t, ω)) ^ 2 ∂μ) =
      2 * occupation T (fun t => occupation t c) := by
  rw [occupation_secondMoment μ hd hM, ← integral_time_square hc hB]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  exact hCov s t hs.1.le ht.1.le

private theorem integral_div_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (X : α → ℝ) (T : ℝ) :
    (∫ x, (X x / T) ^ 2 ∂μ) = (∫ x, X x ^ 2 ∂μ) / T ^ 2 := by
  simp_rw [div_pow, integral_div]

private theorem cesaro_covariance {c : ℝ → ℝ} (hc : Measurable c) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ t, |c t| ≤ B)
    (hCe : Tendsto (fun T => occupation T c / T) atTop (𝓝 0)) :
    Tendsto (fun T => 2 * occupation T (fun s => occupation s c) / T ^ 2) atTop (𝓝 0) := by
  let C : ℝ → ℝ := fun s => occupation s c
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hC : Measurable C := measurable_occupation hc
  have hmeas (T : ℝ) : AEStronglyMeasurable (fun u => C (T * u) / T) ν :=
    ((hC.comp (measurable_const.mul measurable_id)).div_const T).aestronglyMeasurable
  have hbound : ∀ᶠ T : ℝ in atTop, ∀ᵐ u ∂ν, ‖C (T * u) / T‖ ≤ B := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hT, div_le_iff₀ hT]
    calc
      |C (T * u)| ≤ B * (T * u) := norm_occupation_le (mul_nonneg hT.le hu.1.le) hB
      _ = (B * T) * u := (mul_assoc _ _ _).symm
      _ ≤ B * T := mul_le_of_le_one_right (mul_nonneg hB₀ hT.le) hu.2
  have hlim : ∀ᵐ u ∂ν, Tendsto (fun T : ℝ => C (T * u) / T) atTop (𝓝 0) := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu => ?_)
    have h := (hCe.comp ((tendsto_mul_const_atTop_of_pos hu.1).2 tendsto_id)).mul_const u
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change occupation (T * u) c / (T * u) * u = occupation (T * u) c / T
    field_simp [hT.ne', hu.1.ne']
  have hDCT : Tendsto (fun T : ℝ => ∫ u, C (T * u) / T ∂ν) atTop (𝓝 0) := by
    simpa using (tendsto_integral_filter_of_dominated_convergence (μ := ν) (f := fun _ => 0)
      (fun _ => B) (Eventually.of_forall hmeas) hbound (integrable_const B) hlim)
  have h := hDCT.const_mul 2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hscale : T * (∫ u, C (T * u) ∂ν) = occupation T C := by
    change T * (∫ u in Ioc (0 : ℝ) 1, C (T * u)) = ∫ s in Ioc 0 T, C s
    rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hT.le]
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left C (a := 0) (b := 1) T)
  change 2 * (∫ u, C (T * u) / T ∂ν) = 2 * occupation T C / T ^ 2
  rw [integral_div, ← hscale]
  field_simp [hT.ne']

private theorem normalized_occupation_bound {f : ℝ → ℝ} {M T : ℝ}
    (hM : ∀ t, |f t| ≤ M) (hT : 0 < T) : |occupation T f / T| ≤ M := by
  rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
  exact norm_occupation_le hT.le hM

private theorem identify_ae_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℝ × Ω → ℝ} (hd : Measurable d) {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ z, |d z| ≤ M)
    (hzero : Tendsto (fun T : ℝ => ∫ ω, (occupation T (fun s => d (s, ω)) / T) ^ 2 ∂μ)
      atTop (𝓝 0))
    (u : Ω → ℝ) (hu : Measurable u)
    (huLim : ∀ᵐ ω ∂μ, Tendsto (fun T : ℝ => occupation T (fun s => d (s, ω)) / T)
      atTop (𝓝 (u ω))) : ∀ᵐ ω ∂μ, u ω = 0 := by
  let X : ℝ → Ω → ℝ := fun T ω => occupation T (fun s => d (s, ω)) / T
  have hmeas (T : ℝ) : Measurable (X T) := (measurable_occupation_sections hd T).div_const T
  have hbound : ∀ᶠ T in atTop, ∀ ω, |X T ω| ≤ M := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT ω
    exact normalized_occupation_bound (fun s => hM (s, ω)) hT
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun T => X T ω ^ 2) atTop (𝓝 (u ω ^ 2)) :=
    huLim.mono fun ω hω => hω.pow 2
  have hsq : ∀ᶠ T in atTop, ∀ᵐ ω ∂μ, ‖X T ω ^ 2‖ ≤ M ^ 2 := by
    filter_upwards [hbound] with T hT
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg hM₀]
      exact hT ω
  have hDC := tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ => M ^ 2)
    (Eventually.of_forall fun T => ((hmeas T).pow_const 2).aestronglyMeasurable) hsq
    (integrable_const _) hlim
  have hint : Integrable (fun ω => u ω ^ 2) μ := by
    refine (integrable_const (M ^ 2)).mono' (hu.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hlim] with ω hω
    refine tendsto_le_of_eventuallyLE hω.norm tendsto_const_nhds ?_
    filter_upwards [hbound] with T hT
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg hM₀]
    exact hT ω
  have hz : (∫ ω, u ω ^ 2 ∂μ) = 0 := tendsto_nhds_unique hDC hzero
  have hsq0 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (u ω)) hint).mp hz
  exact hsq0.mono fun ω hω => by simpa using hω

private theorem cesaro_limit (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℝ × Ω → ℝ) (hd : Measurable d) (M : ℝ)
    (hM₀ : 0 ≤ M) (hM : ∀ z, |d z| ≤ M) (c : ℝ → ℝ) (hc : Measurable c)
    (B : ℝ) (hB₀ : 0 ≤ B) (hB : ∀ t, |c t| ≤ B)
    (hCov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (∫ ω, d (s, ω) * d (t, ω) ∂μ) = c |s - t|)
    (hCe : Tendsto (fun T => occupation T c / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ∫ ω, (occupation T (fun s => d (s, ω)) / T) ^ 2 ∂μ) atTop (𝓝 0) ∧
      (∀ u : Ω → ℝ, Measurable u →
        (∀ᵐ ω ∂μ, Tendsto (fun T : ℝ => occupation T (fun s => d (s, ω)) / T) atTop (𝓝 (u ω))) →
        ∀ᵐ ω ∂μ, u ω = 0) := by
  have hzero : Tendsto (fun T : ℝ => ∫ ω, (occupation T (fun s => d (s, ω)) / T) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    refine (cesaro_covariance hc hB₀ hB hCe).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [integral_div_sq, covariance_formula Ω μ d hd M hM₀ hM c hc B hB₀ hB hCov T hT]
  exact ⟨hzero, identify_ae_limit μ hd hM₀ hM hzero⟩

/-- Conditional centering kills the product expectation once the time separation is at least the lag. -/
private theorem increment_orthogonality {Ω : Type*} [base : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : ℝ → MeasurableSpace Ω}
    (hF : Monotone F) (hbase : ∀ t, F t ≤ base) {D : ℝ × Ω → ℝ} (hD : Measurable D)
    {M h : ℝ} (hM : ∀ z, |D z| ≤ M)
    (hAdapted : ∀ t, @Measurable Ω ℝ (F (t + h)) _ (fun ω => D (t, ω)))
    (hCenter : ∀ t, μ[fun ω => D (t, ω) | F t] =ᵐ[μ] 0) :
    ∀ s t : ℝ, h ≤ |s - t| → (∫ ω, D (s, ω) * D (t, ω) ∂μ) = 0 := by
  have hD₁ (s : ℝ) : Measurable (fun ω => D (s, ω)) :=
    hD.comp (measurable_const.prodMk measurable_id)
  have hOrdered (s t : ℝ) (hst : s + h ≤ t) : (∫ ω, D (s, ω) * D (t, ω) ∂μ) = 0 := by
    have hs : @Measurable Ω ℝ (F t) _ (fun ω => D (s, ω)) :=
      (hAdapted s).mono (hF hst) le_rfl
    have ht : Integrable (fun ω => D (t, ω)) μ := integrable_bounded (hD₁ t) (fun ω => hM _)
    have hp : Integrable (fun ω => D (s, ω) * D (t, ω)) μ :=
      integrable_bounded ((hD₁ s).mul (hD₁ t)) (fun ω => abs_mul_le_sq (hM _) (hM _))
    have hPull := condExp_mul_of_stronglyMeasurable_left (m := F t) hs.stronglyMeasurable hp ht
    have hZero : μ[fun ω => D (s, ω) * D (t, ω) | F t] =ᵐ[μ] 0 := by
      filter_upwards [hPull, hCenter t] with ω h₁ h₂
      change μ[fun ω => D (s, ω) * D (t, ω) | F t] ω =
        D (s, ω) * μ[fun ω => D (t, ω) | F t] ω at h₁
      simpa only [h₂, Pi.zero_apply, mul_zero] using h₁
    rw [← integral_condExp (hbase t), integral_congr_ae hZero]
    simp
  intro s t hGap
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hGap
    exact hOrdered s t (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hGap
    simpa only [mul_comm] using hOrdered t s (by linarith)

/-- Each section of the strip has length at most `2 * h`. -/
private theorem integral_le_strip {C : ℝ × ℝ → ℝ} (hC : Measurable C) {K T h : ℝ}
    (hK₀ : 0 ≤ K) (hK : ∀ z, |C z| ≤ K) (hT : 0 ≤ T) (hh : 0 ≤ h)
    (hzero : ∀ s t : ℝ, h ≤ |s - t| → C (s, t) = 0) :
    (∫ s in Ioc 0 T, ∫ t in Ioc 0 T, C (s, t)) ≤ T * (2 * h * K) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  have hCint : Integrable C (ν.prod ν) := integrable_bounded hC hK
  have hsection (s : ℝ) : (∫ t, C (s, t) ∂ν) ≤ 2 * h * K := by
    let J := Ioo (s - h) (s + h)
    have hJ : MeasurableSet J := measurableSet_Ioo
    have hcomp : ∀ t, C (s, t) ≤ J.indicator (fun _ => K) t := by
      intro t
      by_cases ht : t ∈ J
      · simpa [ht] using (le_abs_self (C (s, t))).trans (hK (s, t))
      · have hgap : h ≤ |s - t| := le_of_not_gt fun hlt => by
          have hb := abs_lt.mp hlt
          exact ht ⟨by linarith [hb.2], by linarith [hb.1]⟩
        simp [ht, hzero s t hgap]
    have hf : Integrable (fun t => C (s, t)) ν :=
      integrable_bounded (hC.comp (measurable_const.prodMk measurable_id)) (fun t => hK _)
    have hvol : ν.real J ≤ 2 * h := by
      rw [measureReal_restrict_apply hJ]
      calc
        _ ≤ (volume : Measure ℝ).real J := measureReal_mono inter_subset_left (by simp [J, Real.volume_Ioo])
        _ = 2 * h := by
          change (volume : Measure ℝ).real (Ioo (s - h) (s + h)) = 2 * h
          rw [Real.volume_real_Ioo_of_le (by linarith)]
          ring
    calc
      _ ≤ ∫ t, J.indicator (fun _ => K) t ∂ν :=
        integral_mono hf ((integrable_const K).indicator hJ) hcomp
      _ = ν.real J * K := by rw [integral_indicator hJ, setIntegral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hvol hK₀
  calc
    (∫ s, ∫ t, C (s, t) ∂ν ∂ν) ≤ ∫ _ : ℝ, 2 * h * K ∂ν :=
      integral_mono hCint.integral_prod_left (integrable_const _) hsection
    _ = _ := by
      change (∫ _ in Ioc (0 : ℝ) T, 2 * h * K) = _
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, sub_zero, smul_eq_mul]

/-- Shifting a time integral changes it by the integrals over the two endpoint intervals. -/
private theorem occupation_shift_bound {f p : ℝ → ℝ} (hf : Measurable f) (hp : Measurable p)
    {M T h : ℝ} (hF : ∀ s, |f s| ≤ M) (hP : ∀ s, |p s| ≤ M) (hT : 0 ≤ T) (hh : 0 ≤ h) :
    |occupation T (fun s => f s - p s) - occupation T (fun s => f (s + h) - p s)| ≤
      2 * h * M := by
  have hfi := intervalIntegrable_bounded hf hF
  have hpi := intervalIntegrable_bounded hp hP
  have hshift (a b : ℝ) : IntervalIntegrable (fun s => f (s + h)) volume a b :=
    intervalIntegrable_bounded (hf.comp (measurable_id.add_const h)) (fun s => hF (s + h)) a b
  simp only [occupation, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_sub (hfi 0 T) (hpi 0 T),
    intervalIntegral.integral_sub (hshift 0 T) (hpi 0 T), intervalIntegral.integral_comp_add_right,
    zero_add, sub_sub_sub_cancel_right]
  have hEq : (∫ s in (0 : ℝ)..T, f s) - (∫ s in h..(T + h), f s) =
      (∫ s in (0 : ℝ)..h, f s) - (∫ s in T..(T + h), f s) := by
    have h₁ := intervalIntegral.integral_add_adjacent_intervals (hfi 0 h) (hfi h (T + h))
    have h₂ := intervalIntegral.integral_add_adjacent_intervals (hfi 0 T) (hfi T (T + h))
    linarith only [h₁, h₂]
  rw [hEq, sub_eq_add_neg]
  have hEndpoint (a : ℝ) : |∫ s in a..(a + h), f s| ≤ M * h := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + h) (C := M)
        (f := f) fun t _ => by simpa only [Real.norm_eq_abs] using hF t)
  calc
    _ ≤ |∫ s in (0 : ℝ)..h, f s| + |-(∫ s in T..(T + h), f s)| := abs_add_le _ _
    _ ≤ M * h + M * h := by
      rw [abs_neg]
      exact add_le_add (by simpa only [zero_add] using hEndpoint 0) (hEndpoint T)
    _ = _ := by ring

private theorem lagged_bound (Ω : Type*) [base : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : ℝ → MeasurableSpace Ω) (hF : Monotone F)
    (hbase : ∀ t, F t ≤ base) (f p : ℝ × Ω → ℝ) (hf : Measurable f) (hp : Measurable p)
    (M : ℝ) (hM₀ : 0 ≤ M) (hMf : ∀ z, |f z| ≤ M) (hMp : ∀ z, |p z| ≤ M)
    (h : ℝ) (hh : 0 ≤ h)
    (hAdapted : ∀ t, @Measurable Ω ℝ (F (t + h)) _ (fun ω => laggedIncrement h f p (t, ω)))
    (hCenter : ∀ t, μ[fun ω => laggedIncrement h f p (t, ω) | F t] =ᵐ[μ] 0) :
    (∀ T : ℝ, 0 < T →
      (∫ ω, (occupation T (fun s => f (s, ω) - p (s, ω)) / T) ^ 2 ∂μ) ≤
        16 * h * M ^ 2 / T + 8 * h ^ 2 * M ^ 2 / T ^ 2) ∧
    Tendsto (fun T : ℝ => ∫ ω, (occupation T (fun s => f (s, ω) - p (s, ω)) / T) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let D := laggedIncrement h f p
  let Q : ℝ × Ω → ℝ := fun z => f z - p z
  have hD : Measurable D := (hf.comp ((measurable_fst.add_const h).prodMk measurable_snd)).sub hp
  have hQ : Measurable Q := hf.sub hp
  have hsub {a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : |a - b| ≤ 2 * M := by
    rw [sub_eq_add_neg]
    exact (abs_add_le a (-b)).trans (by rw [abs_neg, two_mul]; exact add_le_add ha hb)
  have hMD (z) : |D z| ≤ 2 * M := hsub (hMf _) (hMp _)
  have hMQ (z) : |Q z| ≤ 2 * M := hsub (hMf _) (hMp _)
  let C : ℝ × ℝ → ℝ := fun z => ∫ ω, D (z.1, ω) * D (z.2, ω) ∂μ
  have hC : Measurable C := by
    have hK : Measurable (fun z : (ℝ × ℝ) × Ω => D (z.1.1, z.2) * D (z.1.2, z.2)) :=
      (hD.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hD.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (hK.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hMC (z) : |C z| ≤ (2 * M) ^ 2 := by
    simpa [C, Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => D (z.1, ω) * D (z.2, ω))
        (C := (2 * M) ^ 2) (ae_of_all _ fun ω => by
          simpa only [Real.norm_eq_abs] using abs_mul_le_sq (hMD (z.1, ω)) (hMD (z.2, ω))))
  have hOrtho := increment_orthogonality μ hF hbase hD hMD hAdapted hCenter
  have hBound (T : ℝ) (hT : 0 < T) :
      (∫ ω, (occupation T (fun s => Q (s, ω)) / T) ^ 2 ∂μ) ≤
        16 * h * M ^ 2 / T + 8 * h ^ 2 * M ^ 2 / T ^ 2 := by
    let X : Ω → ℝ := fun ω => occupation T (fun s => Q (s, ω))
    let Y : Ω → ℝ := fun ω => occupation T (fun s => D (s, ω))
    have hY : (∫ ω, Y ω ^ 2 ∂μ) ≤ T * (2 * h * (2 * M) ^ 2) := by
      rw [show (∫ ω, Y ω ^ 2 ∂μ) = ∫ s in Ioc 0 T, ∫ t in Ioc 0 T, C (s, t) from
        occupation_secondMoment μ hD hMD T]
      exact integral_le_strip hC (sq_nonneg _) hMC hT.le hh hOrtho
    have hDiff (ω) : |X ω - Y ω| ≤ 2 * h * M :=
      occupation_shift_bound (hf.comp (measurable_id.prodMk measurable_const))
        (hp.comp (measurable_id.prodMk measurable_const)) (fun s => hMf (s, ω))
        (fun s => hMp (s, ω)) hT.le hh
    have hInt {q : ℝ × Ω → ℝ} (hq : Measurable q) (hb : ∀ z, |q z| ≤ 2 * M) :
        Integrable (fun ω => occupation T (fun s => q (s, ω)) ^ 2) μ := by
      refine integrable_bounded ((measurable_occupation_sections hq T).pow_const 2)
        (B := (2 * M * T) ^ 2) fun ω => ?_
      rw [abs_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 2 * M * T)]
      exact norm_occupation_le hT.le (fun s => hb (s, ω))
    have hXi : Integrable (fun ω => X ω ^ 2) μ := hInt hQ hMQ
    have hYi : Integrable (fun ω => Y ω ^ 2) μ := hInt hD hMD
    have hSq (ω) : X ω ^ 2 ≤ 2 * Y ω ^ 2 + 8 * h ^ 2 * M ^ 2 := by
      have hb : (X ω - Y ω) ^ 2 ≤ (2 * h * M) ^ 2 :=
        sq_le_sq.mpr ((hDiff ω).trans (le_abs_self _))
      nlinarith only [hb, sq_nonneg (X ω - 2 * Y ω)]
    have hSqInt := integral_mono hXi ((hYi.const_mul 2).add (integrable_const _)) hSq
    change (∫ ω, X ω ^ 2 ∂μ) ≤ ∫ ω, 2 * Y ω ^ 2 + 8 * h ^ 2 * M ^ 2 ∂μ at hSqInt
    rw [integral_add (hYi.const_mul 2) (integrable_const _), integral_const_mul] at hSqInt
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hSqInt
    calc
      (∫ ω, (X ω / T) ^ 2 ∂μ) = (∫ ω, X ω ^ 2 ∂μ) / T ^ 2 := integral_div_sq μ X T
      _ ≤ (2 * (∫ ω, Y ω ^ 2 ∂μ) + 8 * h ^ 2 * M ^ 2) / T ^ 2 :=
        div_le_div_of_nonneg_right hSqInt (sq_nonneg _)
      _ ≤ (2 * (T * (2 * h * (2 * M) ^ 2)) + 8 * h ^ 2 * M ^ 2) / T ^ 2 := by
        gcongr
      _ = _ := by field_simp [hT.ne']; ring
  refine ⟨hBound, ?_⟩
  refine squeeze_zero' (g := fun T => 16 * h * M ^ 2 / T + 8 * h ^ 2 * M ^ 2 / T ^ 2)
    (Eventually.of_forall fun T => integral_nonneg fun ω => sq_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact hBound T hT
  · have hinv : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h₁ := hinv.const_mul (16 * h * M ^ 2)
    have h₂ := (hinv.pow 2).const_mul (8 * h ^ 2 * M ^ 2)
    simpa [div_eq_mul_inv, inv_pow] using h₁.add h₂

/-- Orthogonality to all the coboundaries forces a common fixed vector. -/
private theorem coboundaries_dense {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {I : Type*} (P : I → H →L[ℝ] H) (hP : ∀ i x, ‖P i x‖ ≤ ‖x‖)
    (hFixed : ∀ x, (∀ i, P i x = x) → x = 0) {G : Set H} (hG : Dense G) :
    Dense (Submodule.span ℝ (differences P G) : Set H) := by
  let K := Submodule.span ℝ (differences P G)
  have hK : Kᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff Kᗮ).2 ?_
    intro x hx
    apply hFixed x
    intro i
    have hcont : Continuous (fun y : H => ⟪y - P i y, x⟫_ℝ) :=
      (continuous_id.sub (P i).continuous).inner continuous_const
    have hclosed : IsClosed {y : H | ⟪y - P i y, x⟫_ℝ = 0} := isClosed_eq hcont continuous_const
    have hSub : G ⊆ {y : H | ⟪y - P i y, x⟫_ℝ = 0} := fun y hy =>
      (Submodule.mem_orthogonal K x).mp hx _ (Submodule.subset_span ⟨i, y, hy, rfl⟩)
    have h0 := closure_minimal hSub hclosed (hG x)
    change ⟪x - P i x, x⟫_ℝ = 0 at h0
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at h0
    have hn : ‖P i x‖ ^ 2 ≤ ‖x‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hP i x)
    have hs : ‖P i x - x‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real]
      linarith only [h0, hn]
    have hz := le_antisymm hs (sq_nonneg _)
    exact sub_eq_zero.mp (by simpa using hz)
  change Dense (K : Set H)
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    ← Submodule.orthogonal_orthogonal_eq_closure, hK, Submodule.bot_orthogonal_eq_top]
  rfl

private theorem convergence_from_dense_coboundaries
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : Type*) (P : I → H →L[ℝ] H) (hP : ∀ i x, ‖P i x‖ ≤ ‖x‖)
    (hFixed : ∀ x, (∀ i, P i x = x) → x = 0) (G : Set H) (hG : Dense G)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ℕ → H →L[ℝ] E)
    (hA : ∀ n x, ‖A n x‖ ≤ ‖x‖)
    (hConv : ∀ i g, g ∈ G → Tendsto (fun n => A n (g - P i g)) atTop (𝓝 0))
    (x : H) : Tendsto (fun n => A n x) atTop (𝓝 0) := by
  let K := Submodule.span ℝ (differences P G)
  have hSpan (y) (hy : y ∈ K) : Tendsto (fun n => A n y) atTop (𝓝 0) := by
    change y ∈ Submodule.span ℝ (differences P G) at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, g, hg, rfl⟩ := hy
      exact hConv i g hg
    | zero => simp
    | add y z _ _ hy hz => simpa only [map_add, zero_add] using hy.add hz
    | smul a y _ hy => simpa only [map_smul, smul_zero] using hy.const_smul a
  have hDense : Dense (K : Set H) := coboundaries_dense P hP hFixed hG
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hDense x) (ε / 2) (half_pos hε)
  have hSmall := Metric.tendsto_nhds.1 (hSpan y hy) (ε / 2) (half_pos hε)
  filter_upwards [hSmall] with n hn
  rw [dist_zero_right] at hn ⊢
  rw [dist_eq_norm] at hxy
  calc
    ‖A n x‖ = ‖A n (x - y) + A n y‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖A n (x - y)‖ + ‖A n y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖A n y‖ := add_le_add (hA n _) le_rfl
    _ < ε := by linarith only [hxy, hn]

end OMA.OccupationAverages

open OMA.OccupationAverages

theorem OMA.solution : type_of% @OMA.S_mo_199540.main := by
  exact ⟨covariance_formula, cesaro_limit, lagged_bound, convergence_from_dense_coboundaries⟩
