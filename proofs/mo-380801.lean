import OMAStatements.S_mo_380801

/-!
Use trigonometric polynomials whose Fourier coefficients truncate the inverse square roots of
the harmonic numbers on the positive integers. Their order-one Cauchy transforms are power
series partial sums in the disc and vanish on the exterior. Differences of complex logarithms
give uniformly bounded test functions whose pairings with the limiting coefficients diverge.
-/

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate

noncomputable section

namespace OMA.S_mo_380801

private theorem continuous_char (n : ℤ) : Continuous (char n) := by
  unfold char
  fun_prop

private theorem norm_char (n : ℤ) (t : ℝ) : ‖char n t‖ = 1 := by
  simp [char, Complex.norm_exp, Complex.mul_re]

private theorem char_zero (t : ℝ) : char 0 t = 1 := by simp [char]

private theorem char_add (n m : ℤ) (t : ℝ) :
    char (n + m) t = char n t * char m t := by
  simp only [char, ← Complex.exp_add, Int.cast_add]
  congr 1
  ring

private theorem char_nat_mul (n : ℤ) (k : ℕ) (t : ℝ) :
    char ((k : ℤ) * n) t = char n t ^ k := by
  induction k with
  | zero => simp [char_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, char_add, ih, one_mul, pow_succ]

private theorem char_neg_mul (n : ℤ) (t : ℝ) : char (-n) t * char n t = 1 := by
  rw [← char_add, neg_add_cancel, char_zero]

private theorem char_conj (n : ℤ) (t : ℝ) :
    conj (char n t) = char (-n) t := by
  simp [char, ← Complex.exp_conj, map_mul]
  congr 1
  rw [map_ofNat]

private theorem integral_char (n : ℤ) :
    (∫ t in (0 : ℝ)..1, char n t) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn, char_zero]
  let a : ℂ := -(2 * (Real.pi : ℂ) * (n : ℂ)) * Complex.I
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have ha : a ≠ 0 := by
    dsimp [a]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hπ) hn'))
      Complex.I_ne_zero
  have hexp : Complex.exp a = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (-n) using 2
    push_cast
    dsimp [a]
    ring
  have hchar : char n = fun t : ℝ => Complex.exp (a * t) := by
    funext t
    unfold char a
    congr 1
    ring
  rw [hchar, integral_exp_mul_complex ha]
  simp [hn, hexp]

private def harmonicSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, 1 / ((k : ℝ) + 1)

private theorem harmonicSum_mono : Monotone harmonicSum := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hmn)
    (fun _ _ _ => by positivity)

private theorem harmonicSum_nonneg (m : ℕ) : 0 ≤ harmonicSum m := by
  unfold harmonicSum
  positivity

private theorem harmonicSum_one : harmonicSum 1 = 1 := by norm_num [harmonicSum]

private theorem tendsto_harmonicSum : Tendsto harmonicSum atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

private def weight (k : ℕ) : ℝ := (Real.sqrt (harmonicSum k))⁻¹

private theorem weight_zero : weight 0 = 0 := by simp [weight, harmonicSum]

private theorem weight_nonneg (k : ℕ) : 0 ≤ weight k := by unfold weight; positivity

private theorem weight_le_one (k : ℕ) : weight k ≤ 1 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [weight_zero]
  have hh := harmonicSum_mono (show 1 ≤ k from hk)
  rw [harmonicSum_one] at hh
  have hs : 1 ≤ Real.sqrt (harmonicSum k) := by simpa using Real.sqrt_le_sqrt hh
  exact inv_le_one_of_one_le₀ hs

private theorem tendsto_weight : Tendsto weight atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_harmonicSum)

private def limitCoeff (n : ℤ) : ℂ := if 0 ≤ n then weight n.toNat else 0

private theorem limitCoeff_nat (k : ℕ) : limitCoeff (k : ℤ) = (weight k : ℂ) := by
  simp [limitCoeff]

private theorem limitCoeff_neg {n : ℤ} (hn : n < 0) : limitCoeff n = 0 := by
  simp [limitCoeff, not_le.mpr hn]

private abbrev unitMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 1)

private theorem coeff_eq_integral (φ : ℝ → ℂ) (n : ℤ) :
    coeff φ n = ∫ t, char n t * φ t ∂unitMeasure := by
  rw [coeff, intervalIntegral.integral_of_le zero_le_one]

private theorem cauchy_eq_integral (φ : ℝ → ℂ) (z : ℂ) :
    cauchyT 1 φ z = ∫ t, φ t / (1 - char 1 t * z) ∂unitMeasure := by
  simp [cauchyT, intervalIntegral.integral_of_le zero_le_one]

private def density (m : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range m, (weight k : ℂ) * char (-(k : ℤ)) t

private theorem continuous_density (m : ℕ) : Continuous (density m) := by
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_char (-(k : ℤ))))

private theorem density_memLp (m : ℕ) (p : ENNReal) : MemLp (density m) p unitMeasure := by
  apply MemLp.of_bound (continuous_density m).aestronglyMeasurable (m : ℝ)
  filter_upwards with t
  calc
    ‖density m t‖ ≤ ∑ k ∈ Finset.range m, ‖(weight k : ℂ) * char (-(k : ℤ)) t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      simpa [norm_mul, norm_char, Complex.norm_real, abs_of_nonneg (weight_nonneg k)]
        using weight_le_one k
    _ = m := by simp

private theorem coeff_density (m : ℕ) (n : ℤ) :
    coeff (density m) n = if 0 ≤ n ∧ n.toNat < m then limitCoeff n else 0 := by
  classical
  have hterm (k : ℕ) (t : ℝ) :
      char n t * ((weight k : ℂ) * char (-(k : ℤ)) t) =
        (weight k : ℂ) * char (n - (k : ℤ)) t := by
    rw [sub_eq_add_neg, char_add]
    ring
  simp only [coeff, density, Finset.mul_sum, hterm]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, integral_char, mul_ite, mul_one, mul_zero,
      sub_eq_zero]
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn with j
      simp [Finset.sum_ite_eq, limitCoeff_nat]
    · have hne (k : ℕ) : n ≠ (k : ℤ) := by omega
      simp [hn, hne]
  · intro k _
    exact (continuous_const.mul (continuous_char _)).intervalIntegrable _ _

private theorem integrable_density (m : ℕ) : Integrable (density m) unitMeasure :=
  ((continuous_density m).intervalIntegrable 0 1).1

private theorem integrable_bounded_mul {μ : Measure ℝ} {h F : ℝ → ℂ} (hh : Integrable h μ)
    (hF : Measurable F) {C : ℝ} (hbound : ∀ t, ‖F t‖ ≤ C) :
    Integrable (fun t => F t * h t) μ :=
  (hh.norm.const_mul C).mono' (hF.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg _))

private theorem integral_norm_bounded_mul_le {μ : Measure ℝ} {h F : ℝ → ℂ} (hh : Integrable h μ)
    (hF : Measurable F) {C : ℝ} (hbound : ∀ t, ‖F t‖ ≤ C) :
    (∫ t, ‖F t * h t‖ ∂μ) ≤ C * ∫ t, ‖h t‖ ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono (integrable_bounded_mul hh hF hbound).norm (hh.norm.const_mul C)
  intro t
  change ‖F t * h t‖ ≤ C * ‖h t‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg _)

private theorem integrate_series {μ : Measure ℝ} {h G : ℝ → ℂ} (hh : Integrable h μ)
    {F : ℕ → ℝ → ℂ} {u : ℕ → ℝ} (hu : Summable u)
    (hF : ∀ k, Measurable (F k)) (hbound : ∀ k t, ‖F k t‖ ≤ u k)
    (hG : ∀ t, HasSum (fun k => F k t) (G t)) :
    HasSum (fun k => ∫ t, F k t * h t ∂μ) (∫ t, G t * h t ∂μ) := by
  have hInt (k : ℕ) := integrable_bounded_mul hh (hF k) (hbound k)
  have hSum : Summable (fun k => ∫ t, ‖F k t * h t‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun k => integral_norm_bounded_mul_le hh (hF k) (hbound k)) (hu.mul_right _)
  have hEq : (fun t => ∑' k, F k t * h t) = (fun t => G t * h t) :=
    funext fun t => ((hG t).mul_right (h t)).tsum_eq
  simpa only [hEq] using hasSum_integral_of_summable_integral_norm hInt hSum

private theorem integral_kernel {μ : Measure ℝ} {h : ℝ → ℂ} (hh : Integrable h μ)
    (n : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ t, h t / (1 - char n t * z) ∂μ) =
      ∑' k : ℕ, z ^ k * ∫ t, char ((k : ℤ) * n) t * h t ∂μ := by
  have H := integrate_series hh
    (F := fun k t => (char n t * z) ^ k) (G := fun t => (1 - char n t * z)⁻¹)
    (summable_geometric_of_lt_one (norm_nonneg _) hz)
    (fun k => (((continuous_char n).mul continuous_const).pow k).measurable)
    (fun k t => by simp [norm_pow, norm_char])
    (fun t => hasSum_geometric_of_norm_lt_one (by simpa [norm_char] using hz))
  have hterm (k : ℕ) :
      (∫ t, (char n t * z) ^ k * h t ∂μ) = z ^ k * ∫ t, char ((k : ℤ) * n) t * h t ∂μ := by
    rw [← integral_const_mul]
    congr 1
    funext t
    rw [mul_pow, char_nat_mul]
    ring
  simp_rw [hterm] at H
  simpa only [div_eq_mul_inv, mul_comm (h _)] using H.tsum_eq.symm

private theorem coeff_approx (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖limitCoeff n - coeff (density m) n‖ ≤ ε := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp tendsto_weight ε hε
  refine ⟨M, fun m hm n => ?_⟩
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn with k
    by_cases hk : k < m
    · simp [coeff_density, hk, hε.le]
    · have he := (hM k (hm.trans (Nat.le_of_not_gt hk))).le
      simpa [coeff_density, limitCoeff_nat, hk, Real.dist_eq, Complex.norm_real,
        Real.norm_eq_abs] using he
  · simp [coeff_density, hn, limitCoeff_neg (not_le.mp hn), hε.le]

private theorem cauchy_inside (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    cauchyT 1 (density m) z = ∑ k ∈ Finset.range m, z ^ k * (weight k : ℂ) := by
  rw [cauchy_eq_integral, integral_kernel (integrable_density m) 1 hz]
  simp only [mul_one, ← coeff_eq_integral, coeff_density, Int.natCast_nonneg,
    Int.toNat_natCast, true_and, limitCoeff_nat]
  rw [tsum_eq_sum (s := Finset.range m)]
  · exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
  · intro k hk
    simp [Finset.mem_range.not.mp hk]

private def limitPower (z : ℂ) : ℂ := ∑' k : ℕ, z ^ k * (weight k : ℂ)

private theorem cauchy_tendsto_inside (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ Metric.ball 0 1) :
    TendstoUniformlyOn (fun m z => cauchyT 1 (density m) z) limitPower atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hr : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hsub hz₀
  refine (tendstoUniformlyOn_tsum_nat (f := fun k z => z ^ k * (weight k : ℂ))
    (summable_geometric_of_lt_one (norm_nonneg _) hr) ?_).congr ?_
  · intro k z hz
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg k)]
    exact (mul_le_of_le_one_right (by positivity) (weight_le_one k)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (isMaxOn_iff.mp hmax z hz) _)
  · exact .of_forall fun m z hz =>
      (cauchy_inside m (by simpa [Metric.mem_ball, dist_eq_norm] using hsub hz)).symm

private theorem coeff_density_nonpos (m : ℕ) {n : ℤ} (hn : n ≤ 0) :
    coeff (density m) n = 0 := by
  rcases hn.eq_or_lt with rfl | hn
  · simp [coeff_density, limitCoeff, weight_zero]
  · simp [coeff_density, not_le.mpr hn]

private theorem div_one_sub_eq_sub_div {u v x : ℂ} (huv : u * v = 1)
    (hu : 1 - u ≠ 0) (hv : 1 - v ≠ 0) :
    x / (1 - u) = x - x / (1 - v) := by
  field_simp
  linear_combination -x * huv

private theorem cauchy_outside (m : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    cauchyT 1 (density m) z = 0 := by
  have hz0 : z ≠ 0 := by
    intro he
    norm_num [he] at hz
  have hz' : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hu (t : ℝ) : 1 - char 1 t * z ≠ 0 := by
    intro he
    have hn := congrArg norm (sub_eq_zero.mp he)
    simp [norm_char] at hn
    linarith
  have hv (t : ℝ) : 1 - char (-1) t * z⁻¹ ≠ 0 := by
    intro he
    have hn := congrArg norm (sub_eq_zero.mp he)
    simp [norm_char] at hn
    linarith
  have huv (t : ℝ) : (char 1 t * z) * (char (-1) t * z⁻¹) = 1 := by
    calc
      _ = (char (-1) t * char 1 t) * (z * z⁻¹) := by ring
      _ = 1 := by rw [char_neg_mul, mul_inv_cancel₀ hz0, mul_one]
  have hContinuous : Continuous (fun t => density m t / (1 - char (-1) t * z⁻¹)) :=
    (continuous_density m).div (continuous_const.sub ((continuous_char (-1)).mul continuous_const)) hv
  have hInt : Integrable (fun t => density m t / (1 - char (-1) t * z⁻¹)) unitMeasure :=
    (hContinuous.intervalIntegrable 0 1).1
  have h0 : (∫ t, density m t ∂unitMeasure) = 0 := by
    simpa only [coeff_eq_integral, char_zero, one_mul] using
      (coeff_density_nonpos m (n := 0) le_rfl)
  have hneg : (∫ t, density m t / (1 - char (-1) t * z⁻¹) ∂unitMeasure) = 0 := by
    rw [integral_kernel (integrable_density m) (-1) hz']
    simp only [← coeff_eq_integral, mul_neg, mul_one,
      coeff_density_nonpos m (neg_nonpos.mpr (Int.natCast_nonneg _)), mul_zero, tsum_zero]
  calc
    cauchyT 1 (density m) z = ∫ t, density m t / (1 - char 1 t * z) ∂unitMeasure :=
      cauchy_eq_integral _ _
    _ = ∫ t, (density m t - density m t / (1 - char (-1) t * z⁻¹)) ∂unitMeasure :=
      integral_congr_ae (.of_forall fun t => div_one_sub_eq_sub_div (huv t) (hu t) (hv t))
    _ = 0 := by rw [integral_sub (integrable_density m) hInt, h0, hneg, sub_zero]

private theorem cauchy_tendsto_outside (K : Set ℂ) (hsub : K ⊆ {z : ℂ | 1 < ‖z‖}) :
    TendstoUniformlyOn (fun m z => cauchyT 1 (density m) z) (fun _ => 0) atTop K := by
  have h : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
  exact (h.tendstoUniformlyOn_const K).congr
    (.of_forall fun m z hz => (cauchy_outside m (hsub hz)).symm)

/-- The two logarithms have the same real part. Their difference pairs with the positive
Fourier coefficients through a uniformly bounded family of kernels. -/
private def logTest (r : ℝ) (t : ℝ) : ℂ :=
  Complex.log (1 - char (-1) t * (r : ℂ)) - Complex.log (1 - char 1 t * (r : ℂ))

private theorem norm_logTest (r t : ℝ) : ‖logTest r t‖ ≤ 2 * Real.pi := by
  let u : ℂ := 1 - char 1 t * (r : ℂ)
  let v : ℂ := 1 - char (-1) t * (r : ℂ)
  have hv : conj u = v := by simp [u, v, char_conj]
  have hnorm : ‖v‖ = ‖u‖ := by rw [← hv, Complex.norm_conj]
  have heq : logTest r t = ((v.arg - u.arg : ℝ) : ℂ) * Complex.I := by
    change Complex.log v - Complex.log u = _
    simp only [Complex.log, hnorm, Complex.ofReal_sub]
    ring
  rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by linarith [Complex.abs_arg_le_pi v, Complex.abs_arg_le_pi u])

private theorem measurable_logTest (r : ℝ) : Measurable (logTest r) := by
  unfold logTest char
  fun_prop

private def logCoefficient (r : ℝ) (k : ℕ) : ℝ := r ^ (k + 1) / ((k : ℝ) + 1)

private def logTerm (r : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  (logCoefficient r k : ℂ) * (char ((k : ℤ) + 1) t - char (-((k : ℤ) + 1)) t)

private theorem measurable_logTerm (r : ℝ) (k : ℕ) : Measurable (logTerm r k) :=
  (continuous_const.mul ((continuous_char _).sub (continuous_char _))).measurable

private theorem norm_logTerm_le {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (t : ℝ) :
    ‖logTerm r k t‖ ≤ 2 * r ^ (k + 1) := by
  have hchars : ‖char ((k : ℤ) + 1) t - char (-((k : ℤ) + 1)) t‖ ≤ 2 := by
    simpa only [norm_char, one_add_one_eq_two] using
      norm_sub_le (char ((k : ℤ) + 1) t) (char (-((k : ℤ) + 1)) t)
  have hcoef : 0 ≤ logCoefficient r k := by unfold logCoefficient; positivity
  have hd : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [logTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef]
  calc
    _ ≤ r ^ (k + 1) * 2 :=
      mul_le_mul (div_le_self (pow_nonneg hr _) hd) hchars (norm_nonneg _) (pow_nonneg hr _)
    _ = _ := mul_comm _ _

private theorem hasSum_logTest {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (t : ℝ) :
    HasSum (fun k => logTerm r k t) (logTest r t) := by
  have hn (n : ℤ) : ‖char n t * (r : ℂ)‖ < 1 := by
    simpa [norm_char, Complex.norm_real, Real.norm_of_nonneg hr.1.le] using hr.2
  have hterm (k : ℕ) :
      logTerm r k t = (char 1 t * (r : ℂ)) ^ (k + 1) / ((k : ℂ) + 1) -
        (char (-1) t * (r : ℂ)) ^ (k + 1) / ((k : ℂ) + 1) := by
    simp only [logTerm, logCoefficient, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, mul_pow, ← char_nat_mul,
      Int.natCast_succ, mul_neg, mul_one]
    ring
  have hval : logTest r t =
      -Complex.log (1 - char 1 t * (r : ℂ)) - -Complex.log (1 - char (-1) t * (r : ℂ)) := by
    unfold logTest
    abel
  simpa only [hterm, hval] using (Complex.hasSum_taylorSeries_neg_log' (hn 1)).sub
    (Complex.hasSum_taylorSeries_neg_log' (hn (-1)))

private theorem integral_logTerm {ν : Measure ℝ} {h : ℝ → ℂ} (hh : Integrable h ν)
    (hcoeff : ∀ n : ℤ, limitCoeff n = ∫ t, char n t * h t ∂ν) (r : ℝ) (k : ℕ) :
    (∫ t, logTerm r k t * h t ∂ν) = ((logCoefficient r k * weight (k + 1) : ℝ) : ℂ) := by
  have hInt (n : ℤ) : Integrable (fun t => char n t * h t) ν :=
    integrable_bounded_mul hh (continuous_char n).measurable fun t => (norm_char n t).le
  simp only [logTerm, mul_assoc, integral_const_mul, sub_mul, integral_sub (hInt _) (hInt _),
    ← hcoeff, Complex.ofReal_mul]
  have hn : -((k : ℤ) + 1) < 0 := by omega
  rw [limitCoeff_neg hn, sub_zero, ← Int.natCast_succ, limitCoeff_nat]

private theorem log_partial_bound {ν : Measure ℝ} {h : ℝ → ℂ} (hh : Integrable h ν)
    (hcoeff : ∀ n : ℤ, limitCoeff n = ∫ t, char n t * h t ∂ν)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, logCoefficient r k * weight (k + 1)) ≤
      (2 * Real.pi) * ∫ t, ‖h t‖ ∂ν := by
  have hgeom : Summable (fun k : ℕ => r ^ k) :=
    summable_geometric_of_lt_one hr.1.le hr.2
  have hu : Summable (fun k : ℕ => 2 * r ^ (k + 1)) :=
    ((summable_nat_add_iff 1).2 hgeom).mul_left _
  have hSum := integrate_series hh hu (measurable_logTerm r)
    (norm_logTerm_le hr.1.le) (hasSum_logTest hr)
  simp_rw [integral_logTerm hh hcoeff r] at hSum
  have hSum' : HasSum (fun k => logCoefficient r k * weight (k + 1))
      (∫ t, logTest r t * h t ∂ν).re := by
    simpa using Complex.reCLM.hasSum hSum
  calc
    _ ≤ ∑' k, logCoefficient r k * weight (k + 1) :=
      hSum'.summable.sum_le_tsum _ (fun k _ =>
        mul_nonneg (div_nonneg (pow_nonneg hr.1.le _) (by positivity)) (weight_nonneg _))
    _ = (∫ t, logTest r t * h t ∂ν).re := hSum'.tsum_eq
    _ ≤ ‖∫ t, logTest r t * h t ∂ν‖ := Complex.re_le_norm _
    _ ≤ ∫ t, ‖logTest r t * h t‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ (2 * Real.pi) * ∫ t, ‖h t‖ ∂ν :=
      integral_norm_bounded_mul_le hh (measurable_logTest r) (norm_logTest r)

private theorem sqrt_harmonic_le_sum (N : ℕ) :
    Real.sqrt (harmonicSum N) ≤ ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) * weight (k + 1) := by
  calc
    Real.sqrt (harmonicSum N) = Real.sqrt (harmonicSum N) ^ 2 * weight N := by
      unfold weight
      by_cases h : Real.sqrt (harmonicSum N) = 0
      · simp [h]
      · rw [pow_two, mul_assoc, mul_inv_cancel₀ h, mul_one]
    _ = harmonicSum N * weight N := by rw [Real.sq_sqrt (harmonicSum_nonneg N)]
    _ = ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) * weight N := by
      rw [harmonicSum, Finset.sum_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hpos : 0 < Real.sqrt (harmonicSum (k + 1)) := by
        have hle := harmonicSum_mono (Nat.succ_le_succ (Nat.zero_le k))
        rw [harmonicSum_one] at hle
        exact Real.sqrt_pos.2 (zero_lt_one.trans_le hle)
      exact inv_anti₀ hpos (Real.sqrt_le_sqrt (harmonicSum_mono (Finset.mem_range.mp hk)))

private theorem no_measure_coeff {ν : Measure ℝ} {h : ℝ → ℂ} (hh : Integrable h ν)
    (hcoeff : ∀ n : ℤ, limitCoeff n = ∫ t, char n t * h t ∂ν) : False := by
  let B : ℝ := (2 * Real.pi) * ∫ t, ‖h t‖ ∂ν
  have hB (N : ℕ) :
      (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) * weight (k + 1)) ≤ B := by
    let s : Set ℝ := {r | (∑ k ∈ Finset.range N, logCoefficient r k * weight (k + 1)) ≤ B}
    have hs : IsClosed s := by
      apply isClosed_le _ continuous_const
      unfold logCoefficient
      fun_prop
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ s := fun _ hr => log_partial_bound hh hcoeff hr N
    have h1 : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      norm_num [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    simpa [s, logCoefficient] using hs.closure_subset_iff.mpr hsub h1
  have hlim : Tendsto (fun n => Real.sqrt (harmonicSum n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_harmonicSum
  obtain ⟨N, hN⟩ := (hlim.eventually (eventually_gt_atTop B)).exists
  exact (not_lt_of_ge ((sqrt_harmonic_le_sum N).trans (hB N))) hN

end OMA.S_mo_380801

open OMA.S_mo_380801 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380801.main) := by
  intro hmain
  obtain ⟨ν, h, _, hh, hcoeff⟩ :=
    hmain 1 2 density limitCoeff limitPower (fun _ => 0) (by norm_num) (by norm_num)
      (fun m => density_memLp m _) cauchy_tendsto_inside
      (fun K _ hsub => cauchy_tendsto_outside K hsub) coeff_approx
  exact no_measure_coeff hh hcoeff
