import OMAStatements.S_mo_171394

open Finset Set Filter
open scoped ENNReal NNReal Topology
open OMA.S_mo_171394

/-!
The forward differences form a power series whose binomial-transform formula gives analytic
continuation across the part of its convergence circle where the affine multiplier has large
norm. Parseval and Cauchy's estimates give a uniform bound on the normalized derivatives under the
assumption of coefficientwise domination. Summing the resulting coefficient bounds by the binomial
theorem then enlarges the convergence radius.
-/

namespace BinomialSign

private theorem geometric_bound (a : ℕ → ℝ) (ha : ∀ k, 0 < a k)
    (hu : Unimodal a) (hl : LogConcave a) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ n, |a n| ≤ C * q ^ n := by
  obtain ⟨m, _, hd⟩ := hu
  let q := a (m + 1) / a m
  have hq : 0 < q := div_pos (ha _) (ha _)
  have hq1 : q < 1 := (div_lt_one (ha _)).2 (hd m le_rfl)
  have hr : ∀ d : ℕ, a (m + d + 1) ≤ q * a (m + d) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero, q]
      rw [div_mul_cancel₀ _ (ha m).ne']
    | succ d ih =>
      have h := hl (m + d + 1) (by omega)
      have h' := mul_le_mul_of_nonneg_right ih (ha (m + d + 1)).le
      have ht : a (m + d) * a (m + d + 1 + 1) <
          a (m + d) * (q * a (m + d + 1)) := by
        rw [Nat.add_sub_cancel] at h
        nlinarith
      simpa only [Nat.add_succ] using
        (le_of_lt ((mul_lt_mul_iff_right₀ (ha (m + d))).1 ht))
  have htail : ∀ d : ℕ, a (m + d) ≤ a m * q ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        a (m + (d + 1)) ≤ q * a (m + d) := by simpa [Nat.add_assoc] using hr d
        _ ≤ q * (a m * q ^ d) := mul_le_mul_of_nonneg_left ih hq.le
        _ = a m * q ^ (d + 1) := by rw [pow_succ]; ring
  let C := (∑ k ∈ range (m + 1), a k / q ^ k) + 1
  have hC (k : ℕ) (hk : k ≤ m) : a k / q ^ k ≤ C := by
    refine le_trans (Finset.single_le_sum (f := fun i ↦ a i / q ^ i)
      (fun i _ ↦ div_nonneg (ha i).le (pow_nonneg hq.le i)) (mem_range.mpr (Nat.lt_succ_of_le hk))) ?_
    dsimp [C]
    linarith
  refine ⟨C, q, lt_of_lt_of_le (div_pos (ha m) (pow_pos hq m)) (hC m le_rfl),
    hq, hq1, ?_⟩
  intro n
  rw [abs_of_pos (ha n)]
  by_cases hn : n ≤ m
  · exact (div_le_iff₀ (pow_pos hq n)).1 (hC n hn)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
    rw [pow_add, ← mul_assoc]
    exact (htail d).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (pow_pos hq m)).1 (hC m le_rfl)) (pow_nonneg hq.le d))

private def b (a : ℕ → ℝ) (n : ℕ) : ℝ := (fwdDiff 1)^[n] a 0

private theorem b_eq (a : ℕ → ℝ) (n : ℕ) :
    b a n = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * a k * (-1) ^ (n - k) := by
  unfold b
  rw [fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro k hk
  simp; ring

private theorem sums_eq (a : ℕ → ℝ) (n : ℕ) :
    S1 a n = b a (n + 1) ∧ S2 a n = b a (n + 1) + 2 * b a n := by
  have h₁ : S1 a n = b a (n + 1) := by
    unfold S1 b
    rw [Function.iterate_succ_apply, fwdDiff_iter_eq_sum_shift]
    apply sum_congr rfl
    intro k hk
    simp [fwdDiff]; ring
  refine ⟨h₁, ?_⟩
  rw [← h₁, b_eq]
  unfold S1 S2
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  ring

private theorem b_bound (a : ℕ → ℝ) {C q : ℝ} (_hq : 0 ≤ q)
    (ha : ∀ n, |a n| ≤ C * q ^ n) (n : ℕ) :
    |b a n| ≤ C * (q + 1) ^ n := by
  rw [b_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [add_pow, mul_sum]
  apply sum_le_sum
  intro k hk
  have hn : 0 ≤ (n.choose k : ℝ) := Nat.cast_nonneg _
  rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  calc
    (n.choose k : ℝ) * |a k| ≤ (n.choose k : ℝ) * (C * q ^ k) :=
      mul_le_mul_of_nonneg_left (ha k) hn
    _ = _ := by ring

private theorem coefficient_domination (a : ℕ → ℝ)
    (h : ∀ n, 0 ≤ S1 a n * S2 a n) (n : ℕ) :
    |b a n| ≤ |b a n + b a (n + 1)| := by
  have hn := h n
  rw [(sums_eq a n).1, (sums_eq a n).2] at hn
  rw [← sq_le_sq]
  nlinarith

private noncomputable def series (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n, c n * z ^ n

private noncomputable def extension (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  series (fun n ↦ (a n : ℂ)) (z / (1 + z)) / (1 + z)

set_option maxHeartbeats 1500000 in
private theorem local_identity (a : ℕ → ℝ) {C q : ℝ} (hC : 0 < C) (hq : 0 < q)
    (hq1 : q < 1) (ha : ∀ n, |a n| ≤ C * q ^ n) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    series (fun n ↦ (b a n : ℂ)) z = extension a z := by
  let f : ℕ × ℕ → ℂ := fun p ↦ (a p.1 : ℂ) * z ^ p.1 *
    (((p.2 + p.1).choose p.1 : ℂ) * (-z) ^ p.2)
  let t : ℝ := 2 * ‖z‖
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht : t < 1 := by dsimp [t]; linarith
  have hs : Summable (fun p : ℕ × ℕ ↦ C * t ^ p.1 * t ^ p.2) := by
    apply (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ C * t ^ p.1 * t ^ p.2) (fun p ↦ by positivity)).2
    have H := hasSum_geometric_of_lt_one ht0 ht
    refine ⟨fun k ↦ (H.summable.mul_left (C * t ^ k)), ?_⟩
    change Summable (fun k : ℕ ↦ ∑' j : ℕ, (C * t ^ k) * t ^ j)
    simp_rw [tsum_mul_left]
    exact (H.summable.mul_left C).mul_right _
  have habs : Summable (fun p : ℕ × ℕ ↦ ‖f p‖) := by
    apply hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro p
    obtain ⟨k, j⟩ := p
    have hak : |a k| ≤ C := (ha k).trans (mul_le_of_le_one_right hC.le (pow_le_one₀ hq.le hq1.le))
    have hjk : ((j + k).choose k : ℝ) ≤ 2 ^ (j + k) := by
      exact_mod_cast Nat.choose_le_two_pow (j + k) k
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      Complex.norm_natCast, norm_neg, t]
    calc
      |a k| * ‖z‖ ^ k * (((j + k).choose k : ℝ) * ‖z‖ ^ j)
          ≤ C * ‖z‖ ^ k * (2 ^ (j + k) * ‖z‖ ^ j) := by gcongr
      _ = C * (2 * ‖z‖) ^ k * (2 * ‖z‖) ^ j := by simp only [mul_pow, pow_add]; ring
  have hf := habs.of_norm
  have hinner (k : ℕ) := (hasSum_choose_mul_geometric_of_norm_lt_one k
    (r := -z) (by rw [norm_neg]; linarith)).mul_left ((a k : ℂ) * z ^ k)
  have han (n : ℕ) : (b a n : ℂ) * z ^ n = ∑ p ∈ antidiagonal n, f p := by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦ f (k,j)), b_eq,
      Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k + (n - k) = n := by simp only [Finset.mem_range] at hk; omega
    have hnk : n - k + k = n := by omega
    simp only [f, hnk, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    rw [show z ^ n = z ^ k * z ^ (n - k) by rw [← pow_add, hkn]]
    rw [neg_pow z]
    ring
  have he := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq f
  have hfs := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.mpr hf
  have hsum : series (fun n ↦ (b a n : ℂ)) z =
      ∑' n : ℕ, ∑' p : Finset.HasAntidiagonal.antidiagonal n, f p.val := by
    refine tsum_congr fun n ↦ ?_
    rw [han, tsum_fintype]
    exact (sum_finset_coe f (Finset.HasAntidiagonal.antidiagonal n)).symm
  have hz1 : (1 : ℂ) + z ≠ 0 := by
    intro h
    have hh : z = -1 := by linear_combination h
    norm_num [hh] at hz
  have hrew : (∑' (n : ℕ) (p : Finset.HasAntidiagonal.antidiagonal n), f p.val) = ∑' p, f p := by
    exact (hfs.tsum_sigma' (fun n ↦ (hasSum_fintype _).summable)).symm.trans he
  rw [hsum, hrew, hf.tsum_prod' (fun k ↦ (hinner k).summable)]
  unfold extension series
  rw [← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rw [(hinner k).tsum_eq, sub_neg_eq_add, div_pow, pow_succ]
  field_simp

private def region (q : ℝ) : Set ℂ := {z | q * ‖z‖ < ‖1 + z‖}

private theorem region_open (q : ℝ) : IsOpen (region q) := by
  apply isOpen_lt <;> fun_prop

private theorem norm_one_add_sq (z : ℂ) : ‖1 + z‖ ^ 2 = 1 + ‖z‖ ^ 2 + 2 * z.re := by
  rw [Complex.sq_norm, Complex.normSq_add]
  simp [Complex.normSq_eq_norm_sq]

private theorem region_connected {q : ℝ} (_hq : 0 ≤ q) (hq1 : q < 1)
    {r : ℝ≥0∞} (hr : 0 < r) :
    IsPathConnected ({z : ℂ | ‖z‖ₑ < r} ∩ region q) := by
  let U := {z : ℂ | ‖z‖ₑ < r} ∩ region q
  refine ⟨0, by simpa [U, region] using hr, ?_⟩
  intro z hz
  change ‖z‖ₑ < r ∧ q * ‖z‖ < ‖1 + z‖ at hz
  let R := ‖z‖
  let x : ℝ → ℝ := fun t ↦ z.re + t * (R - z.re)
  let s : ℝ := if z.im < 0 then -1 else 1
  let arc : ℝ → ℂ := fun t ↦ ⟨x t, s * Real.sqrt (R ^ 2 - x t ^ 2)⟩
  have hre : z.re ≤ R := Complex.re_le_norm z
  have habs : -R ≤ z.re := (abs_le.mp (Complex.abs_re_le_norm z)).1
  have hs : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hnorm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖arc t‖ = R := by
    have hxl : z.re ≤ x t := by dsimp [x]; nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hre)]
    have hxu : x t ≤ R := by
      dsimp [x]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hre)]
    have hx : 0 ≤ R ^ 2 - x t ^ 2 := by
      have hh := abs_le.mpr ⟨habs.trans hxl, hxu⟩
      nlinarith [sq_le_sq.mpr (hh.trans_eq (abs_of_nonneg (norm_nonneg z)).symm)]
    have hsq : ‖arc t‖ ^ 2 = R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change x t * x t + (s * Real.sqrt (R ^ 2 - x t ^ 2)) *
        (s * Real.sqrt (R ^ 2 - x t ^ 2)) = R ^ 2
      rw [show (s * Real.sqrt (R ^ 2 - x t ^ 2)) *
          (s * Real.sqrt (R ^ 2 - x t ^ 2)) =
          s ^ 2 * Real.sqrt (R ^ 2 - x t ^ 2) ^ 2 by ring, hs, Real.sq_sqrt hx]
      ring
    nlinarith [norm_nonneg (arc t), norm_nonneg z]
  have harc : JoinedIn U z (R : ℂ) := by
    apply JoinedIn.ofLine (f := arc)
    · apply Continuous.continuousOn
      have h : arc = fun t ↦ (x t : ℂ) + (s * Real.sqrt (R ^ 2 - x t ^ 2) : ℝ) * Complex.I := by
        funext t
        apply Complex.ext <;> simp [arc]
      rw [h]
      dsimp [x]
      fun_prop
    · apply Complex.ext
      · simp [arc, x]
      · change s * Real.sqrt (R ^ 2 - x 0 ^ 2) = z.im
        simp only [x, zero_mul, add_zero, R, Complex.sq_norm_sub_sq_re, Real.sqrt_sq_eq_abs]
        by_cases hi : z.im < 0
        · simp [s, hi, abs_of_neg hi]
        · simp [s, hi, abs_of_nonneg (le_of_not_gt hi)]
    · have h : x 1 = R := by dsimp [x]; ring
      apply Complex.ext <;> simp [arc, h]
    · rintro _ ⟨t, ht, rfl⟩
      change ‖arc t‖ₑ < r ∧ q * ‖arc t‖ < ‖1 + arc t‖
      have hn := hnorm t ht
      have hxl : z.re ≤ (arc t).re := by
        change z.re ≤ x t
        dsimp [x]
        nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hre)]
      have hza : ‖1 + z‖ ≤ ‖1 + arc t‖ := by
        have hsq : ‖1 + z‖ ^ 2 ≤ ‖1 + arc t‖ ^ 2 := by
          rw [norm_one_add_sq, norm_one_add_sq, hn]
          dsimp [R]
          linarith
        simpa only [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq
      constructor
      · rw [show ‖arc t‖ₑ = ‖z‖ₑ by simpa only [R, ofReal_norm] using congrArg ENNReal.ofReal hn]
        exact hz.1
      · rw [hn]
        exact hz.2.trans_le hza
  refine (JoinedIn.ofLine (f := fun t : ℝ ↦ ((t * R : ℝ) : ℂ)) ?_ ?_ ?_ ?_).trans harc.symm
  · fun_prop
  · simp
  · simp
  · rintro _ ⟨t, ht, rfl⟩
    have htR : 0 ≤ t * R := mul_nonneg ht.1 (norm_nonneg z)
    have hle : t * R ≤ R := mul_le_of_le_one_left (norm_nonneg z) ht.2
    change ‖((t * R : ℝ) : ℂ)‖ₑ < r ∧
      q * ‖((t * R : ℝ) : ℂ)‖ < ‖1 + ((t * R : ℝ) : ℂ)‖
    constructor
    · apply lt_of_le_of_lt _ hz.1
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg htR]
      exact ENNReal.ofReal_le_ofReal hle
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htR, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hq1.le) htR]

private noncomputable def rad (c : ℕ → ℂ) : ℝ≥0∞ :=
  (FormalMultilinearSeries.ofScalars ℂ c).radius

private theorem series_as_sum (c : ℕ → ℂ) :
    series c = (FormalMultilinearSeries.ofScalars ℂ c).sum := by
  ext z
  exact (FormalMultilinearSeries.ofScalars_sum_eq c z).symm

private theorem series_radius_lower (c : ℕ → ℂ) {C p : ℝ}
    (hp : 0 < p) (h : ∀ n, ‖c n‖ ≤ C * p ^ n) :
    ENNReal.ofReal p⁻¹ ≤ rad c := by
  let r : ℝ≥0 := ⟨p⁻¹, inv_nonneg.mpr hp.le⟩
  have hr : ENNReal.ofReal p⁻¹ = r := by
    exact ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hp.le)
  rw [hr]
  apply FormalMultilinearSeries.le_radius_of_bound _ C
  intro n
  rw [FormalMultilinearSeries.ofScalars_norm]
  calc
    ‖c n‖ * (r : ℝ) ^ n ≤ (C * p ^ n) * (r : ℝ) ^ n := by gcongr; exact h n
    _ = C := by change C * p ^ n * (p⁻¹) ^ n = C; rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, mul_one]

private theorem series_analytic (c : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ₑ < rad c) :
    AnalyticAt ℂ (series c) z := by
  rw [series_as_sum]
  have hr : 0 < rad c := lt_of_le_of_lt (by positivity) hz
  apply ((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall hr).analyticAt_of_mem
  simpa only [Metric.mem_eball, edist_zero_right, rad] using hz

private theorem extension_analytic (a : ℕ → ℝ) {C q : ℝ} (hq : 0 < q)
    (ha : ∀ n, |a n| ≤ C * q ^ n) :
    AnalyticOnNhd ℂ (extension a) (region q) := by
  intro z hz
  change q * ‖z‖ < ‖1 + z‖ at hz
  have hn : 0 < ‖1 + z‖ := (mul_nonneg hq.le (norm_nonneg _)).trans_lt hz
  have hne : (1 : ℂ) + z ≠ 0 := norm_pos_iff.mp hn
  have hh : ‖z / (1 + z)‖ < q⁻¹ := by
    rw [norm_div, div_lt_iff₀ hn]
    rwa [mul_comm q⁻¹, ← div_eq_mul_inv, lt_div_iff₀ hq, mul_comm]
  have hrad := series_radius_lower (fun n ↦ (a n : ℂ)) hq
    (fun n ↦ by simpa using ha n)
  have hser : AnalyticAt ℂ (series (fun n ↦ (a n : ℂ))) (z / (1 + z)) := by
    refine series_analytic _ (lt_of_lt_of_le ?_ hrad)
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hq)).mpr hh
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w) z := by fun_prop
  have hmob : AnalyticAt ℂ (fun w : ℂ ↦ w / (1 + w)) z := analyticAt_id.div hlin hne
  have hcomp : AnalyticAt ℂ (fun w : ℂ ↦ series (fun n ↦ (a n : ℂ)) (w / (1 + w))) z :=
    hser.comp_of_eq hmob rfl
  exact hcomp.div hlin hne

private theorem transform_agreement (a : ℕ → ℝ) {C q : ℝ}
    (hC : 0 < C) (hq : 0 < q) (hq1 : q < 1)
    (ha : ∀ n, |a n| ≤ C * q ^ n)
    (hr : 0 < rad (fun n ↦ (b a n : ℂ))) :
    EqOn (series (fun n ↦ (b a n : ℂ))) (extension a)
      ({z | ‖z‖ₑ < rad (fun n ↦ (b a n : ℂ))} ∩ region q) := by
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z hz ↦ series_analytic _ hz.1) (fun z hz ↦ extension_analytic a hq ha z hz.2)
    (region_connected hq.le hq1 hr).isConnected.isPreconnected (z₀ := 0)
  · simpa [region] using hr
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
    exact local_identity a hC hq hq1 ha (by simpa [Metric.mem_ball, dist_zero_right] using hz)

private theorem transformed_radius_ne_top (a : ℕ → ℝ) {C q : ℝ}
    (hC : 0 < C) (hq : 0 < q) (hq1 : q < 1) (ha : ∀ n, |a n| ≤ C * q ^ n)
    (ha0 : a 0 ≠ 0) : rad (fun n ↦ (b a n : ℂ)) ≠ ⊤ := by
  intro ht
  let B := series (fun n ↦ (b a n : ℂ))
  have hdiff : Differentiable ℂ B := fun z ↦ (series_analytic _
    (by rw [ht]; exact enorm_lt_top)).differentiableAt
  have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ∈ region q := by
    filter_upwards [eventually_cobounded_le_norm (2 / (1 - q)) (E := ℂ)] with z hz
    have H := norm_sub_le (1 + z) (1 : ℂ)
    rw [add_sub_cancel_left, norm_one] at H
    have h := (div_le_iff₀ (sub_pos.mpr hq1)).mp hz
    change q * ‖z‖ < ‖1 + z‖
    nlinarith
  have heq : B =ᶠ[Bornology.cobounded ℂ] extension a := by
    filter_upwards [hev] with z hz
    exact transform_agreement a hC hq hq1 ha (by simp [ht])
      ⟨by rw [ht]; exact enorm_lt_top, hz⟩
  have hInv : Tendsto (fun z : ℂ ↦ (1 + z)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_const_add_cobounded (1 : ℂ))
  have hMob : Tendsto (fun z : ℂ ↦ z / (1 + z)) (Bornology.cobounded ℂ) (𝓝 1) := by
    have hh := tendsto_const_nhds (x := (1 : ℂ)) |>.sub hInv
    apply (by simpa using hh : Tendsto (fun z : ℂ ↦ 1 - (1 + z)⁻¹) _ _).congr'
    filter_upwards [hev] with z hz
    have hne : (1 : ℂ) + z ≠ 0 := norm_pos_iff.mp
      ((mul_nonneg hq.le (norm_nonneg _)).trans_lt hz)
    field_simp
    ring
  have hA : ContinuousAt (series (fun n ↦ (a n : ℂ))) 1 := by
    apply AnalyticAt.continuousAt (𝕜 := ℂ)
    apply series_analytic
    refine lt_of_lt_of_le ?_ (series_radius_lower _ hq (fun n ↦ by simpa using ha n))
    rw [← ofReal_norm, norm_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hq)).mpr (by
      rw [one_lt_inv₀ hq]; exact hq1)
  have hh : Tendsto (fun z : ℂ ↦ series (fun n ↦ (a n : ℂ)) (z / (1 + z)))
      (Bornology.cobounded ℂ) (𝓝 (series (fun n ↦ (a n : ℂ)) 1)) := hA.tendsto.comp hMob
  have hA0 := hh.mul hInv
  have hB : Tendsto B (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    apply Tendsto.congr' heq.symm
    change Tendsto (fun z : ℂ ↦ series (fun n ↦ (a n : ℂ)) (z / (1 + z)) / (1 + z)) _ _
    simpa only [div_eq_mul_inv, mul_zero] using (hA0 : Tendsto (fun z : ℂ ↦ series (fun n ↦ (a n : ℂ)) (z / (1 + z)) * (1 + z)⁻¹) _ _)
  have hzero := congrFun (hdiff.eq_const_of_tendsto_cocompact hB) 0
  have hb : B 0 = (a 0 : ℂ) := by
    rw [show B = (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (b a n : ℂ))).sum from series_as_sum _]
    change FormalMultilinearSeries.ofScalarsSum (fun n ↦ (b a n : ℂ)) (0 : ℂ) = _
    simp [FormalMultilinearSeries.ofScalarsSum_zero, b]
  exact ha0 (by have hh : (a 0 : ℂ) = 0 := hb.symm.trans hzero; exact_mod_cast hh)

private noncomputable def shifted (c : ℕ → ℂ) (k n : ℕ) : ℂ :=
  ((n + k).choose k : ℂ) * c (n + k)

private noncomputable def normalized (f : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  iteratedDeriv k f z / (k.factorial : ℂ)

private theorem shifted_eq (c : ℕ → ℂ) (k n : ℕ) (z : ℂ) :
    ((FormalMultilinearSeries.ofScalars ℂ c).changeOriginSeries k n (fun _ ↦ z))
      (fun _ ↦ 1) = shifted c k n * z ^ n := by
  classical
  rw [FormalMultilinearSeries.changeOriginSeries, _root_.sum_apply, _root_.sum_apply]
  have h (s : {s : Finset (Fin (k + n)) // s.card = n}) :
      ((FormalMultilinearSeries.ofScalars ℂ c).changeOriginSeriesTerm k n s.val s.property
          (fun _ ↦ z)) (fun _ ↦ 1) = c (k + n) * z ^ n := by
    rw [FormalMultilinearSeries.changeOriginSeriesTerm_apply]
    simp only [FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, List.prod_ofFn]
    rw [Finset.prod_piecewise]
    simp [s.property]
  simp_rw [h]
  rw [sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
    ← Nat.choose_symm_add, nsmul_eq_mul, Nat.add_comm k n]
  unfold shifted
  ring

private theorem shifted_radius (c : ℕ → ℂ) (k : ℕ) :
    rad c ≤ rad (shifted c k) := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have h := (FormalMultilinearSeries.ofScalars ℂ c).changeOriginSeries_summable_aux₃ hr k
  apply FormalMultilinearSeries.le_radius_of_summable
  simp only [FormalMultilinearSeries.ofScalars_norm]
  have hk (n : ℕ) : ‖shifted c k n‖ ≤ ‖(FormalMultilinearSeries.ofScalars ℂ c).changeOriginSeries k n‖ := by
    have H := ContinuousMultilinearMap.le_opNorm
      ((FormalMultilinearSeries.ofScalars ℂ c).changeOriginSeries k n) (fun _ ↦ (1 : ℂ))
    simp only [norm_one, prod_const_one, mul_one] at H
    have H' := ContinuousMultilinearMap.le_opNorm
      (((FormalMultilinearSeries.ofScalars ℂ c).changeOriginSeries k n) (fun _ ↦ (1 : ℂ)))
      (fun _ ↦ (1 : ℂ))
    simp only [shifted_eq, one_pow, mul_one, norm_one, prod_const_one] at H'
    exact H'.trans H
  have hh : Summable (fun n ↦ ‖(FormalMultilinearSeries.ofScalars ℂ c).changeOriginSeries k n‖ *
      (r : ℝ) ^ n) := by simpa only [NNReal.summable_coe, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm] using
        (NNReal.summable_coe.mpr h)
  exact hh.of_nonneg_of_le (fun n ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_right (hk n) (by positivity))

private theorem normalized_eq_series (c : ℕ → ℂ) (k : ℕ) {z : ℂ}
    (hz : ‖z‖ₑ < rad c) :
    normalized (series c) k z = series (shifted c k) z := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp := (p.hasFPowerSeriesOnBall (show 0 < p.radius from lt_of_le_of_lt (by positivity) hz)).changeOrigin hz
  have hh := hp.factorial_smul (y := (1 : ℂ)) k
  simp only [zero_add] at hh
  have hEval := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ ℂ) ℂ (fun _ : Fin k ↦ (1 : ℂ))).hasSum
    ((p.changeOriginSeries k).hasSum (mem_eball_zero_iff.mpr
      (hz.trans_le (p.le_changeOriginSeries_radius k))))
  have he : p.changeOrigin z k (fun _ ↦ 1) = series (shifted c k) z := by
    exact (hEval.congr_fun (fun n ↦ (shifted_eq c k n z).symm)).tsum_eq.symm
  rw [normalized, series_as_sum, iteratedDeriv_eq_iteratedFDeriv, ← hh, he, nsmul_eq_mul]
  have hne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

open MeasureTheory AddCircle
open scoped InnerProductSpace ComplexConjugate ContinuousMap

private instance period_positive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable def circlePoint (r : ℝ) : C(AddCircle (1 : ℝ), ℂ) :=
  (r : ℂ) • fourier 1

private theorem norm_circlePoint {r : ℝ} (hr : 0 ≤ r) (t : AddCircle (1 : ℝ)) :
    ‖circlePoint r t‖ = r := by
  change ‖(r : ℂ) * fourier 1 t‖ = r
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, fourier_one, Circle.norm_coe, mul_one]

private theorem circlePoint_pow (r : ℝ) (t : AddCircle (1 : ℝ)) (n : ℕ) :
    circlePoint r t ^ n = (r : ℂ) ^ n * fourier (n : ℤ) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, fourier_add, pow_succ]
    change (r : ℂ) ^ n * fourier (n : ℤ) t * ((r : ℂ) * fourier 1 t) =
      (r : ℂ) ^ n * (r : ℂ) * (fourier (n : ℤ) t * fourier 1 t)
    ring

private noncomputable def toL2 :
    C(AddCircle (1 : ℝ), ℂ) →L[ℂ] Lp ℂ 2 (@haarAddCircle (1 : ℝ) _) :=
  ContinuousMap.toLp 2 haarAddCircle ℂ

private theorem circle_parseval (c : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ENNReal.ofReal r < rad c) (F : C(AddCircle (1 : ℝ), ℂ))
    (hF : ∀ t, F t = series c (circlePoint r t)) :
    HasSum (fun n ↦ (‖c n‖ * r ^ n) ^ 2) (‖toL2 F‖ ^ 2) := by
  let R : ℝ≥0 := ⟨r, hr⟩
  let u : ℕ → ℂ := fun n ↦ c n * (r : ℂ) ^ n
  let v : ℕ → C(AddCircle (1 : ℝ), ℂ) := fun n ↦ u n • fourier (n : ℤ)
  have hc : Summable (fun n ↦ ‖c n‖ * r ^ n) := by
    have hh : (R : ℝ≥0∞) < rad c := by
      have hR : ENNReal.ofReal r = (R : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hr
      exact hR ▸ h
    change Summable (fun n ↦ ‖c n‖ * (R : ℝ) ^ n)
    simpa only [FormalMultilinearSeries.ofScalars_norm] using
      (FormalMultilinearSeries.ofScalars ℂ c).summable_norm_mul_pow hh
  have hv : Summable (fun n ↦ ‖v n‖) := by
    simpa [v, u, norm_smul, fourier_norm, abs_of_nonneg hr] using hc
  have hV : HasSum v F := by
    have hsum : (∑' n, v n) = F := by
      apply ContinuousMap.ext
      intro t
      symm
      rw [hF]
      have HH := (ContinuousMap.evalCLM ℂ t).hasSum hv.of_norm.hasSum
      change series c (circlePoint r t) = (ContinuousMap.evalCLM ℂ t) (∑' n, v n)
      rw [← HH.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      rw [circlePoint_pow]
      change c n * ((r : ℂ) ^ n * fourier (n : ℤ) t) = (c n * (r : ℂ) ^ n) * fourier (n : ℤ) t
      ring
    exact hsum ▸ hv.of_norm.hasSum
  let e : ℕ → Lp ℂ 2 (@haarAddCircle (1 : ℝ) _) := fun n ↦ fourierLp 2 (n : ℤ)
  have he : Orthonormal ℂ e := orthonormal_fourier.comp ((↑) : ℕ → ℤ) Int.ofNat_injective
  have hL : HasSum (fun n ↦ u n • e n) (toL2 F) := by
    simpa only [v, map_smul, e, toL2] using toL2.hasSum hV
  have hfinite (s : Finset ℕ) :
      ‖∑ n ∈ s, u n • e n‖ ^ 2 = ∑ n ∈ s, (‖c n‖ * r ^ n) ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), he.inner_sum u u s]
    change (∑ x ∈ s, conj (u x) * u x).re = _
    simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.re_sum, Complex.ofReal_re, u, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
  exact (hL.norm.pow 2).congr hfinite

private theorem circle_norm_integral (F : C(AddCircle (1 : ℝ), ℂ)) :
    ‖toL2 F‖ ^ 2 = ∫ t : AddCircle (1 : ℝ), ‖F t‖ ^ 2 ∂haarAddCircle := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  unfold toL2
  rw [ContinuousMap.inner_toLp]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have H : Integrable (fun t : AddCircle (1 : ℝ) ↦ ((‖F t‖ ^ 2 : ℝ) : ℂ)) haarAddCircle :=
    (show Continuous _ by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := (integral_re H).symm
  change _ = ∫ t : AddCircle (1 : ℝ), (((‖F t‖ ^ 2 : ℝ) : ℂ)).re ∂haarAddCircle at hh
  simpa only [Complex.ofReal_re] using hh

private theorem circle_norm_mul (r : ℝ) (hr : 0 ≤ r) (F : C(AddCircle (1 : ℝ), ℂ)) :
    ‖toL2 (circlePoint r * F)‖ = r * ‖toL2 F‖ := by
  have H : ‖toL2 (circlePoint r * F)‖ ^ 2 = (r * ‖toL2 F‖) ^ 2 := by
    rw [circle_norm_integral, mul_pow, circle_norm_integral]
    simp_rw [ContinuousMap.mul_apply, norm_mul, norm_circlePoint hr, mul_pow, integral_const_mul]
  nlinarith [norm_nonneg (toL2 (circlePoint r * F)), mul_nonneg hr (norm_nonneg (toL2 F))]

private theorem circle_norm_bound (F G : C(AddCircle (1 : ℝ), ℂ)) {u M : ℝ}
    (hu : 0 ≤ u) (hM : 0 ≤ M) (h : ∀ t, ‖G t‖ ^ 2 ≤ u ^ 2 * ‖F t‖ ^ 2 + M ^ 2) :
    ‖toL2 G‖ ≤ u * ‖toL2 F‖ + M := by
  have hF : Integrable (fun t : AddCircle (1 : ℝ) ↦ u ^ 2 * ‖F t‖ ^ 2) haarAddCircle :=
    (show Continuous _ by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG : Integrable (fun t : AddCircle (1 : ℝ) ↦ ‖G t‖ ^ 2) haarAddCircle :=
    (show Continuous _ by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H : ‖toL2 G‖ ^ 2 ≤ u ^ 2 * ‖toL2 F‖ ^ 2 + M ^ 2 := by
    have H := integral_mono hG (hF.add (integrable_const (M ^ 2))) h
    change (∫ t : AddCircle (1 : ℝ), ‖G t‖ ^ 2 ∂haarAddCircle) ≤
      ∫ t : AddCircle (1 : ℝ), u ^ 2 * ‖F t‖ ^ 2 + M ^ 2 ∂haarAddCircle at H
    rw [integral_add hF (integrable_const (M ^ 2)), integral_const_mul, integral_const] at H
    simpa only [circle_norm_integral, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using H
  nlinarith [norm_nonneg (toL2 G), mul_nonneg hu (norm_nonneg (toL2 F)),
    mul_nonneg (mul_nonneg hu (norm_nonneg (toL2 F))) hM]

private theorem uniform_cauchy {q s R : ℝ} (hq : q < s) {a : ℕ → ℝ}
    (hA : AnalyticOnNhd ℂ (extension a) (region q)) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 < D ∧
      ∀ k z, 0 < ‖z‖ → ‖z‖ ≤ R → s * ‖z‖ ≤ ‖1 + z‖ →
        R / 2 ≤ ‖z‖ → 0 < R →
        ‖normalized (extension a) k z‖ ≤ M * D ^ k := by
  by_cases hR : 0 < R
  · let K : Set ℂ := Metric.closedBall 0 R ∩
        {z : ℂ | R / 2 ≤ ‖z‖ ∧ s * ‖z‖ ≤ ‖1 + z‖}
    have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
      ((isClosed_le (f := fun _ : ℂ ↦ R / 2) (g := fun z ↦ ‖z‖) (by fun_prop) (by fun_prop)).inter
        (isClosed_le (f := fun z : ℂ ↦ s * ‖z‖) (g := fun z ↦ ‖1 + z‖) (by fun_prop) (by fun_prop)))
    have hU : K ⊆ region q := by
      intro z hz
      have hh := hz.2.1
      have hpos : 0 < ‖z‖ := by linarith
      exact (mul_lt_mul_of_pos_right hq hpos).trans_le hz.2.2
    obtain ⟨d, hd, hdU⟩ := hK.exists_cthickening_subset_open (region_open q) hU
    obtain ⟨e, he, heK⟩ := hK.exists_isCompact_cthickening
    let δ := min d e
    have hδ : 0 < δ := lt_min hd he
    have hδU := (Metric.cthickening_mono (min_le_left d e) K).trans hdU
    have hδK : IsCompact (Metric.cthickening δ K) :=
      heK.of_isClosed_subset Metric.isClosed_cthickening
        (Metric.cthickening_mono (min_le_right d e) K)
    have hbound := (hδK.image_of_continuousOn (hA.continuousOn.mono hδU)).isBounded
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbound
    refine ⟨max M 0, δ⁻¹, le_max_right _ _, inv_pos.mpr hδ, ?_⟩
    intro k z hz hzR hzs hzr _
    have hzK : z ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hzR, hzr, hzs⟩
    have hball := Metric.closedBall_subset_cthickening hzK δ
    have hdif : DiffContOnCl ℂ (extension a) (Metric.ball z δ) := by
      refine ⟨hA.differentiableOn.mono (Metric.ball_subset_closedBall.trans (hball.trans hδU)), ?_⟩
      exact hA.continuousOn.mono ((Metric.closure_ball_subset_closedBall).trans (hball.trans hδU))
    have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hδ hdif
      (C := max M 0) (fun w hw ↦ (hM _ ⟨w, hball (Metric.sphere_subset_closedBall hw), rfl⟩).trans
        (le_max_left _ _))
    have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
    rw [normalized, norm_div, Complex.norm_natCast, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hk]
    exact hder.trans_eq (by ring)
  · exact ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ _ _ _ h ↦ False.elim (hR h)⟩

private theorem series_summable_norm (c : ℕ → ℂ) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < rad c) : Summable (fun n ↦ ‖c n‖ * (r : ℝ) ^ n) := by
  simpa only [FormalMultilinearSeries.ofScalars_norm] using
    (FormalMultilinearSeries.ofScalars ℂ c).summable_norm_mul_pow hr

private theorem rad_ge_of_summable (c : ℕ → ℂ) {r : ℝ≥0}
    (h : Summable (fun n ↦ ‖c n‖ * (r : ℝ) ^ n)) : (r : ℝ≥0∞) ≤ rad c := by
  apply FormalMultilinearSeries.le_radius_of_summable
  simpa only [FormalMultilinearSeries.ofScalars_norm] using h

private def timesX (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => c n

private def timesOneAddX (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => c n + c (n + 1)

private theorem affine_rad (c : ℕ → ℂ) :
    rad c ≤ rad (timesX c) ∧ rad c ≤ rad (timesOneAddX c) := by
  have hh (r : ℝ≥0) (hr : (r : ℝ≥0∞) < rad c) :
      Summable (fun n ↦ ‖timesX c n‖ * (r : ℝ) ^ n) := by
    apply (summable_nat_add_iff 1).mp
    simpa [timesX, pow_succ, mul_assoc] using (series_summable_norm c hr).mul_right (r : ℝ)
  constructor
  · exact ENNReal.le_of_forall_nnreal_lt fun r hr ↦ rad_ge_of_summable _ (hh r hr)
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ rad_ge_of_summable _ ?_
    apply ((hh r hr).add (series_summable_norm c hr)).of_nonneg_of_le (fun n ↦ by positivity)
    intro n
    cases n with
    | zero => simp [timesX, timesOneAddX]
    | succ n =>
      simp only [timesX, timesOneAddX]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

private theorem affine_series (c : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ₑ < rad c) :
    series (timesX c) z = z * series c z ∧
      series (timesOneAddX c) z = (1 + z) * series c z - c 0 := by
  have hs (d : ℕ → ℂ) (hd : ‖z‖ₑ < rad d) : Summable (fun n ↦ d n * z ^ n) := by
    apply Summable.of_norm
    simpa [norm_mul, norm_pow] using series_summable_norm d (r := ‖z‖₊) hd
  have h0 := hs c hz
  have hX := hs (timesX c) (hz.trans_le (affine_rad c).1)
  have hG := hs (timesOneAddX c) (hz.trans_le (affine_rad c).2)
  have hF : series (timesX c) z = z * series c z := by
    unfold series
    rw [hX.tsum_eq_zero_add]
    simp only [timesX, pow_zero, zero_mul, zero_add]
    simp_rw [pow_succ, ← mul_assoc, tsum_mul_right]
    rw [mul_comm]
  refine ⟨hF, ?_⟩
  have hterm' (n : ℕ) : timesOneAddX c (n+1) * z ^ (n+1) =
      timesX c (n+1) * z ^ (n+1) + c (n+1) * z ^ (n+1) := by
    simp [timesOneAddX, timesX, add_mul]
  unfold series at *
  rw [hG.tsum_eq_zero_add, hX.tsum_eq_zero_add, h0.tsum_eq_zero_add] at *
  simp only [timesX, timesOneAddX, pow_zero, mul_one, zero_add] at *
  simp_rw [hterm']
  rw [Summable.tsum_add ((summable_nat_add_iff 1).mpr hX) ((summable_nat_add_iff 1).mpr h0)]
  rw [hF]
  ring

private theorem normalized_affine (f : ℂ → ℂ) (A z : ℂ) (k : ℕ)
    (hf : AnalyticAt ℂ f z) :
    normalized (fun w ↦ (A + w) * f w) (k + 1) z =
      (A + z) * normalized f (k + 1) z + normalized f k z := by
  let L : ℂ → ℂ := fun w ↦ A + w
  have hL : ContDiffAt ℂ (k + 1) L z := by dsimp [L]; fun_prop
  have H := iteratedDeriv_fun_mul hL (hf.contDiffAt (n := (k + 1 : ℕ)))
  change iteratedDeriv (k + 1) (fun w ↦ (A + w) * f w) z = _ at H
  have hzero (i : ℕ) (hi : 1 < i) : iteratedDeriv i L z = 0 := by
    unfold L
    rw [iteratedDeriv_const_add (by omega), iteratedDeriv_fun_id]
    simp [show i ≠ 0 by omega, show i ≠ 1 by omega]
  have htail : (∑ i ∈ range k, ((k + 1).choose (i + 1 + 1) : ℂ) *
      iteratedDeriv (i + 1 + 1) L z * iteratedDeriv (k + 1 - (i + 1 + 1)) f z) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [hzero _ (by omega), mul_zero, zero_mul]
  rw [sum_range_succ', sum_range_succ', htail] at H
  simp only [zero_add, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero, Nat.add_sub_cancel, iteratedDeriv_zero] at H
  have hL1 : iteratedDeriv 1 L z = 1 := by simp [L, iteratedDeriv_one]
  rw [hL1, mul_one] at H
  unfold normalized
  rw [H, Nat.factorial_succ, Nat.cast_mul]
  change (_ + (A + z) * _) / _ = _
  have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hn' : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  field_simp
  ring

private noncomputable def cutSeries (c : ℕ → ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hc : ENNReal.ofReal r < rad c) : C(AddCircle (1 : ℝ), ℂ) where
  toFun t := series c (circlePoint r t)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have H := series_analytic c (z := circlePoint r t) (by rwa [← ofReal_norm, norm_circlePoint hr])
    exact H.continuousAt.comp ((circlePoint r).continuous.continuousAt (x := t))

private theorem norm_le_from_sum {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y)
    {c d : ℕ → ℝ} (hc : HasSum c (x ^ 2)) (hd : HasSum d (y ^ 2))
    (h : ∀ n, c n ≤ d n) : x ≤ y := by
  have hh := hc.summable.tsum_le_tsum h hd.summable
  rw [hc.tsum_eq, hd.tsum_eq] at hh
  nlinarith

set_option maxHeartbeats 1500000 in
private theorem derivative_norm_recurrence {c : ℕ → ℂ} {a : ℕ → ℝ} {q s R M D r : ℝ}
    (hR : 0 < R) (hrs : R / 2 ≤ r) (hrR : r < R)
    (hr : ENNReal.ofReal r < rad c) (hs : 0 ≤ s)
    (hM : 0 ≤ M) (hD : 0 < D)
    (hagree : EqOn (series c) (extension a) ({z | ‖z‖ₑ < rad c} ∩ region q))
    (hqs : q < s)
    (hbound : ∀ k z, 0 < ‖z‖ → ‖z‖ ≤ R → s * ‖z‖ ≤ ‖1 + z‖ →
      R / 2 ≤ ‖z‖ → 0 < R → ‖normalized (extension a) k z‖ ≤ M * D ^ k)
    (hdom : ∀ n, ‖c n‖ ≤ ‖c n + c (n + 1)‖) :
    ∃ V : ℕ → ℝ, (∀ k, 0 ≤ V k) ∧
      (∀ k n, ‖shifted c k n‖ * r ^ n ≤ V k) ∧
      (1 - s) * r * V 0 ≤ (1 + R) * M + ‖c 0‖ ∧
      ∀ k, (1 - s) * r * V (k + 1) ≤ 2 * V k + (1 + R) * M * D ^ (k + 1) := by
  have hrp : 0 < r := by linarith
  let X (k : ℕ) := cutSeries (shifted c k) r hrp.le (hr.trans_le (shifted_radius c k))
  let V (k : ℕ) := ‖toL2 (X k)‖
  let F (k : ℕ) := cutSeries (shifted (timesX c) k) r hrp.le
    (hr.trans_le ((affine_rad c).1.trans (shifted_radius _ k)))
  let G (k : ℕ) := cutSeries (shifted (timesOneAddX c) k) r hrp.le
    (hr.trans_le ((affine_rad c).2.trans (shifted_radius _ k)))
  have hparse (d : ℕ → ℂ) (hd : ENNReal.ofReal r < rad d) (k : ℕ) :
      HasSum (fun n ↦ (‖shifted d k n‖ * r ^ n) ^ 2)
        (‖toL2 (cutSeries (shifted d k) r hrp.le (hd.trans_le (shifted_radius d k)))‖ ^ 2) :=
    circle_parseval _ hrp.le (hd.trans_le (shifted_radius d k)) _ (fun _ ↦ rfl)
  have hFG (k : ℕ) : ‖toL2 (F k)‖ ≤ ‖toL2 (G k)‖ := by
    refine norm_le_from_sum (norm_nonneg _) (norm_nonneg _)
      (hparse _ (hr.trans_le (affine_rad c).1) k) (hparse _ (hr.trans_le (affine_rad c).2) k) ?_
    intro n
    have H (j : ℕ) : ‖timesX c j‖ ≤ ‖timesOneAddX c j‖ := by
      cases j with
      | zero => simp [timesX, timesOneAddX]
      | succ j => exact hdom j
    simp only [shifted, norm_mul, Complex.norm_natCast]
    gcongr
    exact H (n + k)
  have hw (t : AddCircle (1 : ℝ)) : ‖circlePoint r t‖ₑ < rad c := by
    rwa [← ofReal_norm, norm_circlePoint hrp.le]
  have hOpen : IsOpen ({z : ℂ | ‖z‖ₑ < rad c}) := by
    exact isOpen_lt (by fun_prop) continuous_const
  have hEqF (t : AddCircle (1 : ℝ)) : series (timesX c) =ᶠ[𝓝 (circlePoint r t)]
      fun w ↦ w * series c w := by
    filter_upwards [hOpen.mem_nhds (hw t)] with w h
    exact (affine_series c h).1
  have hEqG (t : AddCircle (1 : ℝ)) : series (timesOneAddX c) =ᶠ[𝓝 (circlePoint r t)]
      fun w ↦ (1 + w) * series c w - c 0 := by
    filter_upwards [hOpen.mem_nhds (hw t)] with w h
    exact (affine_series c h).2
  have hX (k : ℕ) (t : AddCircle (1 : ℝ)) :
      X k t = normalized (series c) k (circlePoint r t) :=
    (normalized_eq_series c k (hw t)).symm
  have hF (k : ℕ) (t : AddCircle (1 : ℝ)) :
      F k t = normalized (fun w ↦ w * series c w) k (circlePoint r t) := by
    have H := normalized_eq_series (timesX c) k ((hw t).trans_le (affine_rad c).1)
    exact H.symm.trans (by unfold normalized; rw [(hEqF t).iteratedDeriv_eq k])
  have hG (k : ℕ) (t : AddCircle (1 : ℝ)) :
      G k t = normalized (fun w ↦ (1 + w) * series c w - c 0) k (circlePoint r t) := by
    have H := normalized_eq_series (timesOneAddX c) k ((hw t).trans_le (affine_rad c).2)
    exact H.symm.trans (by unfold normalized; rw [(hEqG t).iteratedDeriv_eq k])
  let W : C(AddCircle (1 : ℝ), ℂ) := 1 + circlePoint r
  let K := (1 + R) * M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hWX (k : ℕ) : ‖toL2 (W * X k)‖ ≤ s * r * V k + K * D ^ k := by
    refine circle_norm_bound _ _ (mul_nonneg hs hrp.le) (mul_nonneg hK (pow_nonneg hD.le _)) ?_
    intro t
    let w := circlePoint r t
    have hn : ‖w‖ = r := norm_circlePoint hrp.le t
    change ‖(1 + w) * X k t‖ ^ 2 ≤ (s * r) ^ 2 * ‖X k t‖ ^ 2 + (K * D ^ k) ^ 2
    rw [norm_mul, mul_pow]
    by_cases h : s * r ≤ ‖1 + w‖
    · have hreg : w ∈ region q := by
        change q * ‖w‖ < ‖1 + w‖
        rw [hn]
        exact (mul_lt_mul_of_pos_right hqs hrp).trans_le h
      have hh := (hagree.iteratedDeriv_of_isOpen (hOpen.inter (region_open q)) k)
        ⟨hw t, hreg⟩
      have hxb : ‖X k t‖ ≤ M * D ^ k := by
        rw [hX, normalized, hh, ← normalized]
        exact hbound k w (by rwa [hn]) (by rw [hn]; exact hrR.le) (by rwa [hn]) (by rwa [hn]) hR
      have hwb : ‖1 + w‖ ≤ 1 + R := by
        exact (norm_add_le _ _).trans (by rw [norm_one, hn]; linarith)
      have Hb : ‖1 + w‖ * ‖X k t‖ ≤ K * D ^ k := by
        unfold K
        rw [mul_assoc]
        gcongr
      have Hb2 : (‖1 + w‖ * ‖X k t‖) ^ 2 ≤ (K * D ^ k) ^ 2 := by gcongr
      rw [mul_pow] at Hb2
      linarith [mul_nonneg (sq_nonneg (s * r)) (sq_nonneg ‖X k t‖)]
    · have Hb : ‖1 + w‖ ^ 2 ≤ (s * r) ^ 2 := by gcongr; exact (le_of_not_ge h)
      have H := mul_le_mul_of_nonneg_right Hb (sq_nonneg ‖X k t‖)
      linarith [sq_nonneg (K * D ^ k)]
  refine ⟨V, fun _ ↦ norm_nonneg _, ?_, ?_, ?_⟩
  · intro k n
    have H := hparse c hr k
    have Hn := H.summable.le_tsum n (fun j _ ↦ sq_nonneg (‖shifted c k j‖ * r ^ j))
    rw [H.tsum_eq] at Hn
    nlinarith [norm_nonneg (toL2 (X k)), mul_nonneg (norm_nonneg (shifted c k n))
      (pow_nonneg hrp.le n)]
  · have Hf : F 0 = circlePoint r * X 0 := by
      apply ContinuousMap.ext
      intro t
      simp only [hF, hX, normalized, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        ContinuousMap.mul_apply]
    have Hg : G 0 = W * X 0 - ContinuousMap.const _ (c 0) := by
      apply ContinuousMap.ext
      intro t
      simp only [hG, hX, normalized, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply,
        W, ContinuousMap.add_apply, ContinuousMap.one_apply]
    have Hc : ‖toL2 (ContinuousMap.const (AddCircle (1 : ℝ)) (c 0))‖ = ‖c 0‖ := by
      have H := circle_norm_integral (ContinuousMap.const (AddCircle (1 : ℝ)) (c 0))
      simp at H
      nlinarith [norm_nonneg (toL2 (ContinuousMap.const (AddCircle (1 : ℝ)) (c 0))), norm_nonneg (c 0)]
    have H := hFG 0
    rw [Hf, Hg, circle_norm_mul r hrp.le, map_sub] at H
    have H' := norm_sub_le (toL2 (W * X 0)) (toL2 (ContinuousMap.const _ (c 0)))
    rw [Hc] at H'
    simpa [K] using (show (1 - s) * r * V 0 ≤ K + ‖c 0‖ by
      have Hb := hWX 0
      rw [pow_zero, mul_one] at Hb
      change r * V 0 ≤ _ at H
      linarith)
  · intro k
    have Hf : F (k + 1) = circlePoint r * X (k + 1) + X k := by
      apply ContinuousMap.ext
      intro t
      have H := normalized_affine (series c) 0 (circlePoint r t) k (series_analytic c (hw t))
      simpa only [hF, hX, ContinuousMap.add_apply, ContinuousMap.mul_apply, zero_add] using H
    have Hg : G (k + 1) = W * X (k + 1) + X k := by
      apply ContinuousMap.ext
      intro t
      have d := (series_analytic c (hw t)).contDiffAt (n := (k + 1 : ℕ))
      have hdiff : ContDiffAt ℂ (k + 1) (fun w : ℂ ↦ (1 + w) * series c w) (circlePoint r t) :=
        (contDiffAt_const.add contDiffAt_id).mul d
      have hsub := iteratedDeriv_fun_sub hdiff (contDiffAt_const (c := c 0))
      have H := normalized_affine (series c) 1 (circlePoint r t) k (series_analytic c (hw t))
      simp only [hG, hX, W, ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.one_apply]
      convert H using 1
      unfold normalized
      rw [hsub, iteratedDeriv_const]
      simp
    have H := hFG (k + 1)
    rw [Hf, Hg, map_add, map_add] at H
    have Hf' := norm_add_le (toL2 (circlePoint r * X (k + 1)) + toL2 (X k)) (-toL2 (X k))
    rw [add_neg_cancel_right, norm_neg, circle_norm_mul r hrp.le] at Hf'
    have Hg' := norm_add_le (toL2 (W * X (k + 1))) (toL2 (X k))
    have Hb := hWX (k + 1)
    change r * V (k + 1) ≤ _ + V k at Hf'
    change _ ≤ _ + V k at Hg'
    dsimp [K] at Hb
    linarith

set_option maxHeartbeats 1500000 in
private theorem impossible_domination (a : ℕ → ℝ) {C q : ℝ} (hC : 0 < C) (hq : 0 < q)
    (hq1 : q < 1) (ha : ∀ n, |a n| ≤ C * q ^ n) (ha0 : a 0 ≠ 0)
    (hb : ∀ n, |b a n| ≤ |b a n + b a (n + 1)|) : False := by
  let c : ℕ → ℂ := fun n ↦ (b a n : ℂ)
  have hc : ∀ n, ‖c n‖ ≤ ‖c n + c (n + 1)‖ := by
    intro n
    simpa only [c, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] using hb n
  have hp := series_radius_lower c (show 0 < q + 1 by linarith)
    (fun n ↦ by simpa [c] using b_bound a hq.le ha n)
  have hp0 : 0 < rad c := (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hp
  have hpt : rad c ≠ ⊤ := transformed_radius_ne_top a hC hq hq1 ha ha0
  let R := (rad c).toReal
  have hR : 0 < R := ENNReal.toReal_pos hp0.ne' hpt
  have hRad : ENNReal.ofReal R = rad c := ENNReal.ofReal_toReal hpt
  obtain ⟨s, hqs, hs1⟩ := exists_between hq1
  obtain ⟨M, D, hM, hD, hbd⟩ :=
    uniform_cauchy (R := R) hqs (extension_analytic a hq ha)
  have hagree := transform_agreement a hC hq hq1 ha hp0
  let δ := (1 - s) * (R / 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let P := 2 / δ
  let Q := ((1 + R) * M + ‖c 0‖) / δ
  let J := max 1 (max (2 * P) D)
  let H := 2 * Q
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hJ : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
  have hPJ : 2 * P ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hDJ : D ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  let t := (2 * J)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨r, hr0, hrR⟩ := exists_between (max_lt (show R / 2 < R by linarith)
    (show R - t < R by linarith))
  have hrs : R / 2 ≤ r := (le_max_left _ _).trans hr0.le
  have hrp : 0 < r := by linarith
  have hr : ENNReal.ofReal r < rad c := by rw [← hRad]; exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR
  obtain ⟨V, hV0, hcoef, hVbase, hVstep⟩ := derivative_norm_recurrence hR hrs hrR hr
    (hq.trans hqs).le hM hD hagree hqs hbd hc
  have hδr : δ ≤ (1 - s) * r := mul_le_mul_of_nonneg_left hrs (sub_nonneg.mpr hs1.le)
  have hVbase' : V 0 ≤ Q := (le_div_iff₀ hδ).mpr (by
    linarith [mul_le_mul_of_nonneg_right hδr (hV0 0)])
  have hVstep' (k : ℕ) : V (k + 1) ≤ P * V k + Q * D ^ (k + 1) := by
    have hQδ : (1 + R) * M ≤ Q * δ := by
      dsimp [Q]
      rw [div_mul_cancel₀ _ hδ.ne']
      linarith [norm_nonneg (c 0)]
    have hPδ : P * δ = 2 := div_mul_cancel₀ _ hδ.ne'
    have H₁ := mul_le_mul_of_nonneg_right hδr (hV0 (k + 1))
    have H₂ := mul_le_mul_of_nonneg_right hQδ (pow_nonneg hD.le (k + 1))
    apply (mul_le_mul_iff_left₀ hδ).mp
    rw [add_mul, mul_right_comm P (V k) δ, hPδ, mul_right_comm Q (D ^ (k + 1)) δ]
    rw [mul_comm (V (k + 1)) δ]
    exact H₁.trans ((hVstep k).trans (add_le_add_right H₂ _))
  have hAll (k : ℕ) : V k ≤ H * J ^ k := by
    induction k with
    | zero => simp only [pow_zero, mul_one]; dsimp [H]; linarith
    | succ k ih =>
      have h₁ := mul_le_mul_of_nonneg_left ih hP
      have h₂ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hD.le hDJ (k + 1)) hQ
      have h₃ := mul_le_mul_of_nonneg_right hPJ (mul_nonneg hQ (pow_nonneg hJ.le k))
      refine (hVstep' k).trans ((add_le_add h₁ h₂).trans ?_)
      rw [pow_succ (n := k)]
      dsimp [H]
      nlinarith only [h₃]
  have hterm (n k : ℕ) (hk : k ∈ range (n + 1)) :
      ‖c n‖ * (t ^ k * r ^ (n - k) * (n.choose k : ℝ)) ≤ H * (1 / 2 : ℝ) ^ k := by
    have hnk : n - k + k = n := by simp only [Finset.mem_range] at hk; omega
    have hh := (hcoef k (n - k)).trans (hAll k)
    simp only [shifted, hnk, norm_mul, Complex.norm_natCast] at hh
    have Ht := mul_le_mul_of_nonneg_right hh (pow_nonneg ht.le k)
    have hJt : J * t = 1 / 2 := by dsimp [t]; field_simp
    rw [mul_assoc H, ← mul_pow, hJt] at Ht
    calc
      _ = ((n.choose k : ℝ) * ‖c n‖ * r ^ (n - k)) * t ^ k := by ring
      _ ≤ _ := Ht
  have hsum (n : ℕ) : ‖c n‖ * (t + r) ^ n ≤ 2 * H := by
    rw [add_pow, mul_sum]
    refine (sum_le_sum (hterm n)).trans ?_
    rw [← mul_sum]
    have Hs := hasSum_geometric_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have Hsum := Hs.summable.sum_le_tsum (range (n + 1)) (fun k _ ↦ by positivity)
    rw [Hs.tsum_eq] at Hsum
    norm_num at Hsum
    nlinarith [mul_le_mul_of_nonneg_left Hsum hH]
  let r' : ℝ≥0 := ⟨t + r, by positivity⟩
  have hlarge : (r' : ℝ≥0∞) ≤ rad c := by
    apply FormalMultilinearSeries.le_radius_of_bound _ (2 * H)
    intro n
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact hsum n
  have htr : R < t + r := by linarith [(le_max_right (R / 2) (R - t)).trans_lt hr0]
  have htr' := (ENNReal.ofReal_lt_ofReal_iff (show 0 < t + r by positivity)).mpr htr
  rw [hRad, ENNReal.ofReal_eq_coe_nnreal (show 0 ≤ t + r by positivity)] at htr'
  exact (not_lt_of_ge hlarge) htr'

end BinomialSign

theorem OMA.solution : type_of% @OMA.S_mo_171394.main := by
  intro a ha hu hl
  obtain ⟨C, q, hC, hq, hq1, hgeom⟩ := BinomialSign.geometric_bound a ha hu hl
  by_contra! h
  have hdom := BinomialSign.coefficient_domination a h
  exact BinomialSign.impossible_domination a hC hq hq1 hgeom (ha 0).ne' hdom
