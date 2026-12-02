import OMAStatements.S_mo_179951
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Filter Set MeasureTheory OMA.S_mo_179951
open scoped Topology

private theorem amplitude_pos (n : ℕ) : 0 < amplitude n := by
  unfold amplitude
  positivity

private theorem amplitude_sum : HasSum amplitude (1 / 2) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_left (1 / 4)
  rw [show (1 / 4 : ℝ) * (1 - 1 / 2)⁻¹ = 1 / 2 by norm_num] at h
  exact h.congr_fun fun _ => rfl

private theorem amplitude_sq_sum : HasSum (fun n => amplitude n ^ 2) (1 / 12) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).mul_left (1 / 16)
  rw [show (1 / 16 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / 12 by norm_num] at h
  refine h.congr_fun fun n => ?_
  rw [amplitude, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

private theorem correlation_nonneg (rate : ℕ → ℝ) (r : ℝ) :
    0 ≤ correlation rate r :=
  tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

private theorem correlation_dom {rate : ℕ → ℝ} (hrate : ∀ n, 0 < rate n)
    (n : ℕ) (r : ℝ) :
    ‖amplitude n ^ 2 * Real.exp (-rate n * |r|)‖ ≤ amplitude n ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [hrate n])
      (abs_nonneg r)))

private theorem correlation_continuous {rate : ℕ → ℝ} (hrate : ∀ n, 0 < rate n) :
    Continuous (correlation rate) :=
  continuous_tsum (fun n => by fun_prop) amplitude_sq_sum.summable (correlation_dom hrate)

private theorem correlation_limit {rate : ℕ → ℝ} (hrate : ∀ n, 0 < rate n) :
    Tendsto (correlation rate) atTop (𝓝 0) := by
  have hterm (n : ℕ) :
      Tendsto (fun r : ℝ => amplitude n ^ 2 * Real.exp (-rate n * |r|)) atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_atBot.comp
      ((tendsto_abs_atTop_atTop (G := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos (hrate n)))
    simpa using hexp.const_mul (amplitude n ^ 2)
  -- The summable majorant permits Tannery's theorem as in `proofs/mo-173003.lean`.
  unfold correlation
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence amplitude_sq_sum.summable hterm
      (Eventually.of_forall fun r n => correlation_dom hrate n r)

private theorem threshold_ge_nat (cut : ℕ → ℝ) (n : ℕ) :
    (n : ℝ) + 1 ≤ threshold cut n := by
  induction n with
  | zero => simp [threshold]
  | succ n ih =>
    rw [threshold, Nat.cast_succ]
    exact (add_le_add ih le_rfl).trans (le_max_left _ _)

private theorem cut_le_threshold (cut : ℕ → ℝ) (n : ℕ) : cut n ≤ threshold cut n := by
  cases n <;> exact le_max_right _ _

private theorem slow_correlation (g : ℝ → ℝ) (hg : Tendsto g atTop (𝓝 0)) :
    ∃ (rate : ℕ → ℝ) (r₀ : ℝ), (∀ n, 0 < rate n) ∧ 0 < r₀ ∧
      Continuous (correlation rate) ∧ Tendsto (correlation rate) atTop (𝓝 0) ∧
      ∀ r ≥ r₀, g r ≤ correlation rate r := by
  have hcut (n : ℕ) : ∃ c : ℝ, ∀ r ≥ c, g r ≤ amplitude n ^ 2 * Real.exp (-1) := by
    have hn : 0 < amplitude n ^ 2 * Real.exp (-1) :=
      mul_pos (pow_pos (amplitude_pos n) 2) (Real.exp_pos _)
    obtain ⟨c, hc⟩ := eventually_atTop.mp ((tendsto_order.mp hg).2 _ hn)
    exact ⟨c, fun r hr => (hc r hr).le⟩
  choose cut hcut using hcut
  let R := threshold cut
  let rate (n : ℕ) : ℝ := 1 / R (n + 1)
  have hR (n : ℕ) : 0 < R n := by
    have h := threshold_ge_nat cut n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith only [h, hn]
  have hrate (n : ℕ) : 0 < rate n := one_div_pos.mpr (hR _)
  refine ⟨rate, R 0, hrate, hR 0, correlation_continuous hrate, correlation_limit hrate, ?_⟩
  intro r hr
  have hrpos : 0 < r := (hR 0).trans_le hr
  have hex : ∃ k : ℕ, r < R k := by
    obtain ⟨k, hk⟩ := exists_nat_gt r
    exact ⟨k, hk.trans_le ((le_add_of_nonneg_right zero_le_one).trans
      (threshold_ge_nat cut k))⟩
  have hfind := Nat.find_spec hex
  cases heq : Nat.find hex with
  | zero =>
    rw [heq] at hfind
    exact (not_lt_of_ge hr hfind).elim
  | succ n =>
    have hlow : R n ≤ r := le_of_not_gt (Nat.find_min hex (heq ▸ Nat.lt_succ_self n))
    have hupp : r ≤ R (n + 1) := by
      rw [heq] at hfind
      exact hfind.le
    have harg : -1 ≤ -rate n * |r| := by
      rw [abs_of_pos hrpos, neg_mul, neg_le_neg_iff, show rate n = 1 / R (n + 1) from rfl,
        one_div_mul_eq_div]
      exact (div_le_one (hR _)).mpr hupp
    calc
      g r ≤ amplitude n ^ 2 * Real.exp (-1) := hcut n r ((cut_le_threshold cut n).trans hlow)
      _ ≤ amplitude n ^ 2 * Real.exp (-rate n * |r|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (sq_nonneg _)
      _ ≤ correlation rate r :=
        (amplitude_sq_sum.summable.of_norm_bounded (fun k => correlation_dom hrate k r)).le_tsum n
          (fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

private theorem fluctuation_bound {Ω : Type*} {X : ℕ → ℝ → Ω → ℝ}
    (hX : ∀ n t ω, |X n t ω| ≤ 1) (t : ℝ) (ω : Ω) :
    |fluctuation X t ω| ≤ 1 / 2 := by
  have hterm (n : ℕ) : ‖amplitude n * X n t ω‖ ≤ amplitude n := by
    rw [norm_mul, Real.norm_of_nonneg (amplitude_pos n).le, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (amplitude_pos n).le (hX n t ω)
  have hs : Summable (fun n => ‖amplitude n * X n t ω‖) :=
    amplitude_sum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  rw [← Real.norm_eq_abs, fluctuation, ← amplitude_sum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm amplitude_sum.summable)

private theorem integral_mul_fluctuation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → ℝ → Ω → ℝ}
    (hMeas : ∀ n t, Measurable (X n t)) (hX : ∀ n t ω, |X n t ω| ≤ 1) (t : ℝ)
    {Y : Ω → ℝ} (hY : Measurable Y) (hYb : ∀ ω, |Y ω| ≤ 1) :
    (∫ ω, Y ω * fluctuation X t ω ∂μ) =
      ∑' n, amplitude n * (∫ ω, Y ω * X n t ω ∂μ) := by
  let f (n : ℕ) (ω : Ω) : ℝ := amplitude n * (Y ω * X n t ω)
  have hf (n : ℕ) : Measurable (f n) := measurable_const.mul (hY.mul (hMeas n t))
  have hb (n : ℕ) (ω : Ω) : ‖f n ω‖ ≤ amplitude n := by
    simp only [f, norm_mul, Real.norm_eq_abs, abs_of_pos (amplitude_pos n)]
    exact mul_le_of_le_one_right (amplitude_pos n).le
      (mul_le_one₀ (hYb ω) (abs_nonneg _) (hX n t ω))
  have hi (n : ℕ) : Integrable (f n) μ :=
    Integrable.of_bound (hf n).aestronglyMeasurable (amplitude n) (Eventually.of_forall (hb n))
  have hs : Summable (fun n => ∫ ω, ‖f n ω‖ ∂μ) :=
    amplitude_sum.summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => by
        calc
          _ ≤ ∫ _ : Ω, amplitude n ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Eventually.of_forall (hb n))
          _ = amplitude n := by simp)
  calc
    _ = ∫ ω, ∑' n, f n ω ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      change Y ω * (∑' n, amplitude n * X n t ω) = ∑' n, f n ω
      rw [← tsum_mul_left]
      exact tsum_congr fun n => by
        dsimp [f]
        ring
    _ = ∑' n, (∫ ω, f n ω ∂μ) := (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = _ := by simp only [f, integral_const_mul]

private theorem intensity_moments (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → ℝ → Ω → ℝ) (rate : ℕ → ℝ)
    (hMeas : ∀ n t, Measurable (X n t)) (hX : ∀ n t ω, |X n t ω| ≤ 1)
    (hZero : ∀ n t, (∫ ω, X n t ω ∂μ) = 0)
    (hPair : ∀ i j s t, (∫ ω, X i s ω * X j t ω ∂μ) =
      if j = i then Real.exp (-rate i * |s - t|) else 0) (s t : ℝ) :
    (∫ ω, mixedIntensity X s ω ∂μ) = 1 ∧
      (∫ ω, mixedIntensity X s ω * mixedIntensity X t ω ∂μ) =
        1 + correlation rate (s - t) := by
  have hm (u : ℝ) : Measurable (fluctuation X u) :=
    Measurable.tsum (fun n => measurable_const.mul (hMeas n u))
  have hb (u : ℝ) : ∀ᵐ ω ∂μ, ‖fluctuation X u ω‖ ≤ 1 / 2 :=
    Eventually.of_forall (fluctuation_bound hX u)
  have hi (u : ℝ) : Integrable (fluctuation X u) μ :=
    Integrable.of_bound (hm u).aestronglyMeasurable (1 / 2) (hb u)
  have hmean (u : ℝ) : (∫ ω, fluctuation X u ω ∂μ) = 0 := by
    simpa [hZero] using
      (integral_mul_fluctuation (μ := μ) hMeas hX u (Y := fun _ => 1)
        measurable_const (fun _ => by norm_num))
  have hProbe (j : ℕ) : (∫ ω, fluctuation X s ω * X j t ω ∂μ) =
      amplitude j * Real.exp (-rate j * |s - t|) := by
    calc
      _ = ∫ ω, X j t ω * fluctuation X s ω ∂μ := by
        simp only [mul_comm (fluctuation X s _)]
      _ = ∑' i, amplitude i * (if j = i then Real.exp (-rate i * |s - t|) else 0) := by
        rw [integral_mul_fluctuation hMeas hX s (hMeas j t) (hX j t)]
        refine tsum_congr fun i => ?_
        rw [show (∫ ω, X j t ω * X i s ω ∂μ) = (∫ ω, X i s ω * X j t ω ∂μ) by
          simp only [mul_comm (X j t _)], hPair]
      _ = _ := by
        rw [tsum_eq_single j]
        · simp
        · intro i hij
          simp [Ne.symm hij]
  have hCov : (∫ ω, fluctuation X s ω * fluctuation X t ω ∂μ) =
      correlation rate (s - t) := by
    rw [integral_mul_fluctuation hMeas hX t (hm s)
      (fun ω => (fluctuation_bound hX s ω).trans (by norm_num))]
    simp_rw [hProbe, correlation, pow_two, mul_assoc]
  have hprod : Integrable (fun ω => fluctuation X s ω * fluctuation X t ω) μ :=
    (hi s).mul_bdd (hm t).aestronglyMeasurable (hb t)
  have hone : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
  constructor
  · change (∫ ω, 1 + fluctuation X s ω ∂μ) = 1
    rw [integral_add hone (hi s), hmean]
    simp
  · have hExpand (ω : Ω) :
        mixedIntensity X s ω * mixedIntensity X t ω =
          (1 + fluctuation X s ω) + (fluctuation X t ω + fluctuation X s ω * fluctuation X t ω) := by
      unfold mixedIntensity
      ring
    have hLeft : Integrable (fun ω => 1 + fluctuation X s ω) μ := hone.add (hi s)
    have hRight :
        Integrable (fun ω => fluctuation X t ω + fluctuation X s ω * fluctuation X t ω) μ :=
      (hi t).add hprod
    simp_rw [hExpand]
    rw [integral_add hLeft hRight,
      integral_add hone (hi s), integral_add (hi t) hprod, hmean s, hmean t, hCov]
    simp

private theorem poisson_series (m : ℝ) :
    HasSum (fun n => (-1 : ℝ) ^ n * poissonWeight m n) (Real.exp (-2 * m)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (-m)).mul_left (Real.exp (-m))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -m + -m = -2 * m by ring] at h
  refine h.congr_fun fun n => ?_
  simp only [poissonWeight, show -m = (-1) * m by ring, mul_pow]
  ring

private theorem symbol_bounds (u : ℝ) : 0 ≤ oneSidedSymbol u ∧ oneSidedSymbol u ≤ 1 := by
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · rw [oneSidedSymbol, indicator_of_mem hu]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mem_Ioi.mp hu).le)⟩
  · simp [oneSidedSymbol, hu]

private theorem symbol_fourier (r : ℝ) :
    (∫ u : ℝ, (oneSidedSymbol u : ℂ) *
      Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I * (u : ℂ))) = lagKernel r := by
  -- As in `proofs/mo-471273.lean`, the integrand is an exponential
  -- multiplied by the indicator of the positive half-line.
  have hterm (u : ℝ) :
      (oneSidedSymbol u : ℂ) *
        Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I * (u : ℂ)) =
      (Ioi (0 : ℝ)).indicator (fun x : ℝ => Complex.exp (complexRate r * (x : ℂ))) u := by
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · rw [oneSidedSymbol, indicator_of_mem hu, indicator_of_mem hu, Complex.ofReal_exp,
        ← Complex.exp_add]
      simp [complexRate, add_mul]
    · simp [oneSidedSymbol, hu]
  have hre : (complexRate r).re < 0 := by
    simp [complexRate, Complex.mul_re]
  simp_rw [hterm]
  rw [integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi hre 0]
  simp [lagKernel, div_eq_mul_inv]

private theorem repulsion_formula (r : ℝ) :
    repulsion r = 1 / (1 + (2 * Real.pi) ^ 2 * r ^ 2) := by
  simp only [repulsion, lagKernel, norm_neg, norm_inv, inv_pow, Complex.sq_norm, one_div]
  congr 1
  simp [complexRate, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  ring

private theorem repulsion_bounds (r : ℝ) (hr : 1 ≤ r) :
    (1 / (1 + (2 * Real.pi) ^ 2)) / r ^ 2 ≤ repulsion r ∧
      repulsion r ≤ (1 / (2 * Real.pi) ^ 2) / r ^ 2 := by
  have hr2 : 1 ≤ r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have hpos : 0 < (2 * Real.pi) ^ 2 := by positivity
  rw [repulsion_formula, div_div, div_div]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    calc
      1 + (2 * Real.pi) ^ 2 * r ^ 2 ≤ r ^ 2 + (2 * Real.pi) ^ 2 * r ^ 2 :=
        add_le_add hr2 le_rfl
      _ = (1 + (2 * Real.pi) ^ 2) * r ^ 2 := by ring
  · exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one)

theorem OMA.solution : type_of% @OMA.S_mo_179951.main := by
  refine ⟨slow_correlation, ?_, ?_, intensity_moments, poisson_series, ?_,
    symbol_fourier, repulsion_formula, repulsion_bounds⟩
  · intro rate
    refine ⟨?_, correlation_nonneg rate⟩
    simpa only [correlation, abs_zero, mul_zero, Real.exp_zero, mul_one] using
      amplitude_sq_sum.tsum_eq
  · intro Ω X hX t ω
    have h := abs_le.mp (fluctuation_bound hX t ω)
    unfold mixedIntensity
    constructor <;> linarith only [h.1, h.2]
  · exact ⟨symbol_bounds, by
      unfold oneSidedSymbol
      rw [integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero]⟩
