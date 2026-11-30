import OMAStatements.S_mo_167633
import Mathlib

namespace OMA.P_mo_167633

open MeasureTheory Set Metric

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- difference bound for the radial kernel -/
lemma ker_diff (b q r d : ℝ) (hb : 1 ≤ b) (hq : 1 / 8 ≤ q) (hr : 1 / 4 ≤ r) (hd : |q - r| ≤ d) :
    |Real.sin (b * q) / q - Real.sin (b * r) / r| ≤ 40 * b * d := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hd0 : 0 ≤ d := le_trans (abs_nonneg _) hd
  have h1 : |Real.sin (b * q) - Real.sin (b * r)| ≤ b * d := by
    calc |Real.sin (b * q) - Real.sin (b * r)| ≤ |b * q - b * r| := Real.abs_sin_sub_sin_le _ _
      _ = b * |q - r| := by rw [← mul_sub, abs_mul, abs_of_pos (by linarith)]
      _ ≤ b * d := by gcongr
  have h2 : |Real.sin (b * r)| ≤ 1 := Real.abs_sin_le_one _
  have e : Real.sin (b * q) / q - Real.sin (b * r) / r
      = (Real.sin (b * q) - Real.sin (b * r)) / q + Real.sin (b * r) * (r - q) / (q * r) := by
    field_simp
    ring
  rw [e]
  have h3 : |(Real.sin (b * q) - Real.sin (b * r)) / q| ≤ 8 * (b * d) := by
    rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
    have : 0 ≤ b * d := by positivity
    nlinarith
  have h4 : |Real.sin (b * r) * (r - q) / (q * r)| ≤ 32 * d := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hq0 hr0), div_le_iff₀ (mul_pos hq0 hr0)]
    have h5 : |r - q| ≤ d := by rw [abs_sub_comm]; exact hd
    have h6 : |Real.sin (b * r)| * |r - q| ≤ 1 * d :=
      mul_le_mul h2 h5 (abs_nonneg _) zero_le_one
    have h7 : 1 / 32 ≤ q * r := by nlinarith
    nlinarith
  calc _ ≤ |(Real.sin (b * q) - Real.sin (b * r)) / q|
        + |Real.sin (b * r) * (r - q) / (q * r)| := abs_add_le _ _
    _ ≤ 8 * (b * d) + 32 * d := add_le_add h3 h4
    _ ≤ 40 * b * d := by nlinarith

/-- radial profile of the test function -/
noncomputable def G (b : ℝ) (r : ℝ) : ℝ :=
  (Ioc (1 / 4 : ℝ) (1 / 2)).indicator (fun r => Real.sin (b * r) / r) r

/-- radial lower profile -/
noncomputable def Lr (b : ℝ) (r : ℝ) : ℝ :=
  (Ioc (1 / 4 : ℝ) (1 / 2)).indicator (fun r => (Real.sin (b * r) ^ 2 - 1 / 8) / r ^ 2) r

/-- the test function -/
noncomputable def F (b : ℝ) (y : E3) : ℂ := ((G b ‖y‖ : ℝ) : ℂ)

lemma G_meas (b : ℝ) : Measurable (G b) :=
  (by fun_prop : Measurable fun r : ℝ => Real.sin (b * r) / r).indicator measurableSet_Ioc

lemma Lr_meas (b : ℝ) : Measurable (Lr b) :=
  (by fun_prop : Measurable fun r : ℝ => (Real.sin (b * r) ^ 2 - 1 / 8) / r ^ 2).indicator
    measurableSet_Ioc

lemma G_abs (b r : ℝ) : |G b r| ≤ 4 := by
  unfold G
  by_cases h : r ∈ Ioc (1 / 4 : ℝ) (1 / 2)
  · rw [indicator_of_mem h]
    have hr0 : 0 < r := by linarith [h.1]
    rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
    have := Real.abs_sin_le_one (b * r)
    linarith [h.1]
  · rw [indicator_of_notMem h]; simp

lemma integrable_of_bdd_supp (h : E3 → ℝ) (hm : Measurable h) (Mb : ℝ)
    (hb : ∀ y, |h y| ≤ Mb) (hs : ∀ y, 1 / 2 < ‖y‖ → h y = 0) : Integrable h := by
  have hi : Integrable ((closedBall (0 : E3) (1 / 2)).indicator (fun _ => Mb)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 _) continuousOn_const)
  refine hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ closedBall (0 : E3) (1 / 2)
  · rw [indicator_of_mem hy]; exact hb y
  · rw [indicator_of_notMem hy, hs y (by simpa using hy)]; simp

/-- one-dimensional integral lower bound -/
lemma radial_low (b : ℝ) (hb : 16 ≤ b) :
    1 / 32 ≤ ∫ r in Ioi (0 : ℝ), r ^ 2 • Lr b r := by
  have e : (fun r : ℝ => r ^ 2 • Lr b r)
      = (Ioc (1 / 4 : ℝ) (1 / 2)).indicator (fun r => Real.sin (b * r) ^ 2 - 1 / 8) := by
    funext r
    unfold Lr
    by_cases h : r ∈ Ioc (1 / 4 : ℝ) (1 / 2)
    · rw [indicator_of_mem h, indicator_of_mem h]
      have hr0 : r ≠ 0 := by linarith [h.1]
      rw [smul_eq_mul]
      field_simp
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  have e2 : Ioi (0 : ℝ) ∩ Ioc (1 / 4 : ℝ) (1 / 2) = Ioc (1 / 4 : ℝ) (1 / 2) := by
    ext r
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith [h.1], h⟩
  rw [e, setIntegral_indicator measurableSet_Ioc, e2,
    ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hb0 : b ≠ 0 := by linarith
  have e3 : ∫ r in (1 / 4 : ℝ)..(1 / 2), Real.sin (b * r) ^ 2
      = b⁻¹ • ∫ x in b * (1 / 4)..b * (1 / 2), Real.sin x ^ 2 :=
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hb0
  rw [e3, integral_sin_sq, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  have s1 : Real.sin (b * (1 / 4)) * Real.cos (b * (1 / 4)) ≥ -1 := by
    nlinarith [Real.sin_sq_add_cos_sq (b * (1 / 4)),
      sq_nonneg (Real.sin (b * (1 / 4)) + Real.cos (b * (1 / 4)))]
  have s2 : Real.sin (b * (1 / 2)) * Real.cos (b * (1 / 2)) ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (b * (1 / 2)),
      sq_nonneg (Real.sin (b * (1 / 2)) - Real.cos (b * (1 / 2)))]
  have hbp : 0 < b := by linarith
  have key : 1 / 16 ≤ b⁻¹ * ((Real.sin (b * (1 / 4)) * Real.cos (b * (1 / 4))
      - Real.sin (b * (1 / 2)) * Real.cos (b * (1 / 2)) + b * (1 / 2) - b * (1 / 4)) / 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ hbp]
    linarith
  linarith

/-- the real convolution value is bounded below near the origin -/
lemma J_low (b : ℝ) (hb : 16 ≤ b) (x : E3) (hx : ‖x‖ ≤ 1 / (400 * b)) :
    3 * volume.real (ball (0 : E3) 1) / 32
      ≤ ∫ y : E3, Real.sin (b * ‖x - y‖) / ‖x - y‖ * G b ‖y‖ := by
  have hbp : 0 < b := by linarith
  have hx8 : ‖x‖ ≤ 1 / 8 := by
    refine hx.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- pointwise facts on the annulus
  have pw : ∀ y : E3, ‖y‖ ∈ Ioc (1 / 4 : ℝ) (1 / 2) →
      1 / 8 ≤ ‖x - y‖ ∧
      |Real.sin (b * ‖x - y‖) / ‖x - y‖ - Real.sin (b * ‖y‖) / ‖y‖| ≤ 1 / 10 := by
    intro y hy
    have hd : |‖x - y‖ - ‖y‖| ≤ ‖x‖ := by
      have := abs_norm_sub_norm_le (y - x) y
      rw [norm_sub_rev x y]
      simpa using this
    have hq : 1 / 8 ≤ ‖x - y‖ := by
      have := (abs_le.1 hd).1
      linarith [hy.1]
    refine ⟨hq, ?_⟩
    have := ker_diff b ‖x - y‖ ‖y‖ (1 / (400 * b)) (by linarith) hq hy.1.le (hd.trans hx)
    refine this.trans (le_of_eq ?_)
    field_simp
    norm_num
  have hLow : ∀ y : E3, Lr b ‖y‖ ≤ Real.sin (b * ‖x - y‖) / ‖x - y‖ * G b ‖y‖ := by
    intro y
    unfold Lr G
    by_cases hy : ‖y‖ ∈ Ioc (1 / 4 : ℝ) (1 / 2)
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      obtain ⟨hq, hdiff⟩ := pw y hy
      have hg := G_abs b ‖y‖
      unfold G at hg
      rw [indicator_of_mem hy] at hg
      set g := Real.sin (b * ‖y‖) / ‖y‖ with hgdef
      set u := Real.sin (b * ‖x - y‖) / ‖x - y‖
      have hr0 : 0 < ‖y‖ := by linarith [hy.1]
      have e1 : (Real.sin (b * ‖y‖) ^ 2 - 1 / 8) / ‖y‖ ^ 2 = g ^ 2 - 1 / (8 * ‖y‖ ^ 2) := by
        rw [hgdef]; field_simp
      have e2 : (1 : ℝ) / 2 ≤ 1 / (8 * ‖y‖ ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [hy.2, hy.1]
      rw [e1]
      have h1 := abs_le.1 hdiff
      have h2 := abs_le.1 hg
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]; simp
  have hi1 : Integrable (fun y : E3 => Lr b ‖y‖) := by
    refine integrable_of_bdd_supp _ ((Lr_meas b).comp measurable_norm) 16 ?_ ?_
    · intro y
      unfold Lr
      by_cases hy : ‖y‖ ∈ Ioc (1 / 4 : ℝ) (1 / 2)
      · rw [indicator_of_mem hy]
        have hr0 : 0 < ‖y‖ := by linarith [hy.1]
        have hs := Real.sin_sq_le_one (b * ‖y‖)
        have hs0 := sq_nonneg (Real.sin (b * ‖y‖))
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖y‖ ^ 2), div_le_iff₀ (by positivity)]
        have : (1 : ℝ) / 16 ≤ ‖y‖ ^ 2 := by nlinarith [hy.1]
        have : |Real.sin (b * ‖y‖) ^ 2 - 1 / 8| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        linarith
      · rw [indicator_of_notMem hy]; simp
    · intro y hy
      unfold Lr
      rw [indicator_of_notMem (fun h => by linarith [h.2])]
  have hi2 : Integrable (fun y : E3 => Real.sin (b * ‖x - y‖) / ‖x - y‖ * G b ‖y‖) := by
    refine integrable_of_bdd_supp _ ?_ 32 ?_ ?_
    · exact (by fun_prop : Measurable fun y : E3 => Real.sin (b * ‖x - y‖) / ‖x - y‖).mul
        ((G_meas b).comp measurable_norm)
    · intro y
      by_cases hy : ‖y‖ ∈ Ioc (1 / 4 : ℝ) (1 / 2)
      · obtain ⟨hq, -⟩ := pw y hy
        have hg := G_abs b ‖y‖
        have hu : |Real.sin (b * ‖x - y‖) / ‖x - y‖| ≤ 8 := by
          have hq0 : 0 < ‖x - y‖ := by linarith
          rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
          have := Real.abs_sin_le_one (b * ‖x - y‖)
          linarith
        rw [abs_mul]
        calc _ ≤ 8 * 4 := mul_le_mul hu hg (abs_nonneg _) (by norm_num)
          _ = 32 := by norm_num
      · unfold G
        rw [indicator_of_notMem hy]; simp
    · intro y hy
      unfold G
      rw [indicator_of_notMem (fun h => by linarith [h.2])]; simp
  have hrad := integral_fun_norm_addHaar (volume : Measure E3) (Lr b)
  have hfin : Module.finrank ℝ E3 = 3 := by simp
  rw [hfin] at hrad
  have hκ : 0 ≤ volume.real (ball (0 : E3) 1) := measureReal_nonneg
  calc 3 * volume.real (ball (0 : E3) 1) / 32
      ≤ 3 * (volume.real (ball (0 : E3) 1) * ∫ r in Ioi (0 : ℝ), r ^ 2 • Lr b r) := by
        have := radial_low b hb
        nlinarith
    _ = ∫ y : E3, Lr b ‖y‖ := by
        rw [hrad]; simp [nsmul_eq_mul]
    _ ≤ _ := integral_mono hi1 hi2 hLow

lemma F_meas (b : ℝ) : Measurable (F b) :=
  Complex.measurable_ofReal.comp ((G_meas b).comp measurable_norm)

lemma F_norm_le (b : ℝ) (y : E3) :
    ‖F b y‖ ≤ ‖(closedBall (0 : E3) (1 / 2)).indicator (fun _ => (4 : ℝ)) y‖ := by
  unfold F
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases hy : y ∈ closedBall (0 : E3) (1 / 2)
  · rw [indicator_of_mem hy]
    simpa using G_abs b ‖y‖
  · rw [indicator_of_notMem hy]
    have : G b ‖y‖ = 0 := by
      unfold G
      rw [indicator_of_notMem]
      intro h
      exact hy (by simpa using h.2)
    simp [this]

lemma F_memLp (b : ℝ) : MemLp (F b) 2 volume :=
  (memLp_indicator_const 2 measurableSet_closedBall (4 : ℝ)
    (Or.inr measure_closedBall_lt_top.ne)).mono (F_meas b).aestronglyMeasurable
    (Filter.Eventually.of_forall (F_norm_le b))

lemma T_val (φ : E3 → ℂ) (hφ : ∀ z, ‖z‖ ≤ 1 → φ z = 1) (b : ℝ) (hb : 16 ≤ b) (x : E3)
    (hx : ‖x‖ ≤ 1 / (400 * b)) :
    OMA.S_mo_167633.T φ b (F b) x
      = ((∫ y : E3, Real.sin (b * ‖x - y‖) / ‖x - y‖ * G b ‖y‖ : ℝ) : ℂ) := by
  unfold OMA.S_mo_167633.T
  have hof := integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure E3))
    (f := fun y : E3 => Real.sin (b * ‖x - y‖) / ‖x - y‖ * G b ‖y‖)
  refine Eq.trans ?_ hof
  congr 1
  funext y
  show _ = ((Real.sin (b * ‖x - y‖) / ‖x - y‖ * G b ‖y‖ : ℝ) : ℂ)
  unfold F
  by_cases hy : ‖y‖ ∈ Ioc (1 / 4 : ℝ) (1 / 2)
  · have hx8 : ‖x‖ ≤ 1 / 8 := by
      refine hx.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1 : ‖x - y‖ ≤ 1 := by
      have := norm_sub_le x y
      linarith [hy.2]
    rw [hφ _ h1]
    push_cast
    ring
  · have : G b ‖y‖ = 0 := by
      unfold G
      rw [indicator_of_notMem hy]
    simp [this]

end OMA.P_mo_167633

open MeasureTheory Set Metric OMA.P_mo_167633 in
theorem OMA.solution : type_of% @OMA.S_mo_167633.main := by
  intro H
  let fb : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : E3 → ℂ, φ = fun z => ((fb z : ℝ) : ℂ) := ⟨_, rfl⟩
  have hφ1 : ∀ z : E3, ‖z‖ ≤ 1 → φ z = 1 := by
    intro z hz
    rw [hφdef]
    show ((fb z : ℝ) : ℂ) = 1
    rw [fb.one_of_mem_closedBall (by simpa using hz)]
    simp
  have hφs : ∀ n : ℕ, ContDiff ℝ n φ := by
    intro n
    rw [hφdef]
    exact Complex.ofRealCLM.contDiff.comp fb.contDiff
  have hφc : HasCompactSupport φ := by
    rw [hφdef]
    exact fb.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨C, hC, h⟩ := H φ hφs hφc (fun z hz => hφ1 z hz.le)
  have hJ := J_low
  have hκe : volume (ball (0 : E3) 1) = ENNReal.ofReal (volume.real (ball (0 : E3) 1)) :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hκ : 0 < volume.real (ball (0 : E3) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  generalize volume.real (ball (0 : E3) 1) = κ at hJ hκe hκ
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt κ := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.2 hκ
  have hss : s * s = κ := by rw [hsdef]; exact Real.mul_self_sqrt hκ.le
  obtain ⟨t, ht⟩ : ∃ t, t = 2000000 * C / (κ * s) + 4 := ⟨_, rfl⟩
  have ht4 : 4 ≤ t := by
    have : 0 ≤ 2000000 * C / (κ * s) := by positivity
    linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨b, hbdef⟩ : ∃ b, b = t ^ 2 := ⟨_, rfl⟩
  have hb16 : 16 ≤ b := by rw [hbdef]; nlinarith
  have hbp : 0 < b := by linarith
  have h := h b b (by linarith) le_rfl (F b) (F b) (F_memLp b) (F_memLp b)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / (400 * b) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = 3 * κ / 32 := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  have hlow : eLpNorm ((closedBall (0 : E3) δ).indicator (fun _ => (c1 ^ 2 : ℝ))) 2 volume
      ≤ eLpNorm (fun x => OMA.S_mo_167633.T φ b (F b) x * OMA.S_mo_167633.T φ b (F b) x)
        2 volume := by
    refine eLpNorm_mono fun x => ?_
    by_cases hx : x ∈ closedBall (0 : E3) δ
    · rw [indicator_of_mem hx]
      have hx' : ‖x‖ ≤ 1 / (400 * b) := by rw [← hδ]; simpa using hx
      rw [T_val φ hφ1 b hb16 x hx']
      have hJ' := hJ b hb16 x hx'
      rw [← hc1] at hJ'
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (le_trans hc10 hJ')]
      nlinarith
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  have hup : eLpNorm (F b) 2 volume
      ≤ eLpNorm ((closedBall (0 : E3) (1 / 2)).indicator (fun _ => (4 : ℝ))) 2 volume :=
    eLpNorm_mono (F_norm_le b)
  have hfin : Module.finrank ℝ E3 = 3 := by simp
  have h2 : (1 / (2 : ENNReal).toReal) = (1 / 2 : ℝ) := by simp
  rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by norm_num),
    Measure.addHaar_closedBall _ _ hδ0, hfin, hκe, h2] at hlow
  rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by norm_num),
    Measure.addHaar_closedBall _ _ (by norm_num), hfin, hκe, h2] at hup
  have eL : ‖(c1 ^ 2 : ℝ)‖ₑ * (ENNReal.ofReal (δ ^ 3) * ENNReal.ofReal κ) ^ (1 / 2 : ℝ)
      = ENNReal.ofReal (c1 ^ 2 * (s / (8000 * t ^ 3))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by norm_num), Real.enorm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← Real.sqrt_eq_rpow]
    have : δ ^ 3 * κ = (s / (8000 * t ^ 3)) ^ 2 := by
      rw [hδ, hbdef, ← hss]
      field_simp
      ring
    rw [this, Real.sqrt_sq (by positivity)]
  have eU : ‖(4 : ℝ)‖ₑ * (ENNReal.ofReal ((1 / 2) ^ 3) * ENNReal.ofReal κ) ^ (1 / 2 : ℝ)
      = ENNReal.ofReal (4 * Real.sqrt (κ / 8)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by norm_num), Real.enorm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← Real.sqrt_eq_rpow]
    congr 1
    ring
  rw [eL] at hlow
  rw [eU] at hup
  have h3 := hlow.trans (h.trans (mul_le_mul' (mul_le_mul' le_rfl hup) hup))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hbb : b ^ (1 / 2 : ℝ) * b ^ (3 / 2 : ℝ) = t ^ 4 := by
    rw [← Real.rpow_add hbp]
    norm_num
    rw [hbdef]
    ring
  rw [hbb] at h3
  have h4 : C / t ^ 4 * (4 * Real.sqrt (κ / 8)) * (4 * Real.sqrt (κ / 8))
      = 2 * C * κ / t ^ 4 := by
    have := Real.mul_self_sqrt (show 0 ≤ κ / 8 by positivity)
    calc C / t ^ 4 * (4 * Real.sqrt (κ / 8)) * (4 * Real.sqrt (κ / 8))
        = C / t ^ 4 * 16 * (Real.sqrt (κ / 8) * Real.sqrt (κ / 8)) := by ring
      _ = 2 * C * κ / t ^ 4 := by rw [this]; ring
  rw [h4] at h3
  have h5 : c1 ^ 2 * s * t ≤ 16000 * C * κ := by
    have e : c1 ^ 2 * (s / (8000 * t ^ 3)) = c1 ^ 2 * s * t / (8000 * t ^ 4) := by
      field_simp
    have e' : 2 * C * κ / t ^ 4 = 16000 * C * κ / (8000 * t ^ 4) := by
      field_simp
      ring
    rw [e, e', div_le_div_iff_of_pos_right (by positivity)] at h3
    exact h3
  have h6 : t * (κ * s) = 2000000 * C + 4 * (κ * s) := by
    rw [ht]
    field_simp
  have h7 : c1 ^ 2 * s * t = 9 / 1024 * κ * (t * (κ * s)) := by
    rw [hc1]
    ring
  rw [h7, h6] at h5
  nlinarith [mul_pos hκ hC, mul_pos hκ (mul_pos hκ hs)]
