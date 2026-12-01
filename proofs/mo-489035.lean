import OMAStatements.S_mo_489035
import Mathlib

open Filter Set
open scoped Topology

namespace OMA.P489035

private def power (j : ℕ) : ℕ := 2 ^ (j + 1)

private lemma power_strictMono : StrictMono power :=
  (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).comp (fun _ _ h => Nat.succ_lt_succ h)

private lemma power_pos (j : ℕ) : 0 < power j := by
  unfold power
  positivity

private lemma power_mod_two (j : ℕ) : power j % 2 = 0 := by
  simp [power, pow_succ]

private lemma zero_not_mem : 0 ∉ range power := by
  rintro ⟨j, hj⟩
  exact (power_pos j).ne' hj

private noncomputable def spike : ℕ → ℝ := (range power).indicator Nat.cast

private noncomputable def marker : ℕ → ℝ := (range power).indicator fun _ => 1

/-- At each power of two starting at two, the coefficients at that index
and the next one are respectively the index and one minus the index. -/
private noncomputable def coeff : ℕ → ℝ
  | 0 => 0
  | n + 1 => spike (n + 1) - spike n + marker n

private lemma coeff_power (j : ℕ) : coeff (power j) = (power j : ℝ) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (power_pos j).ne'
  have hn' : n ∉ range power := by
    rintro ⟨k, hk⟩
    have hj := power_mod_two j
    have hk' := power_mod_two k
    omega
  have hj : n + 1 ∈ range power := ⟨j, hn⟩
  rw [hn]
  simp [coeff, spike, marker, hj, hn']

private lemma summable_indicator_iff (f : ℕ → ℝ) :
    Summable ((range power).indicator f) ↔ Summable (fun j => f (power j)) := by
  have h := power_strictMono.injective.summable_iff
    (f := (range power).indicator f) (fun n hn => indicator_of_notMem hn f)
  simpa only [Function.comp_def, indicator_of_mem (mem_range_self _)] using h.symm

private lemma sum_marker_tendsto :
    Tendsto (fun N => ∑ n ∈ Finset.range N, marker n) atTop atTop := by
  have hnonneg : ∀ n, 0 ≤ marker n := indicator_nonneg (fun _ _ => zero_le_one)
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp ?_
  intro h
  have hs : Summable (fun _ : ℕ => (1 : ℝ)) := (summable_indicator_iff _).mp h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)

private lemma sum_coeff (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), coeff n =
      (∑ n ∈ Finset.range N, marker n) + spike N := by
  induction N with
  | zero => simp [coeff, spike, indicator_of_notMem zero_not_mem]
  | succ N ih =>
    rw [Finset.sum_range_succ coeff, ih, Finset.sum_range_succ marker, coeff]
    ring

private lemma sum_coeff_tendsto :
    Tendsto (fun N => ∑ n ∈ Finset.range N, coeff n) atTop atTop := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_atTop_mono (fun N => ?_) sum_marker_tendsto
  rw [sum_coeff]
  have hnonneg : ∀ n, 0 ≤ spike n := indicator_nonneg (fun n _ => Nat.cast_nonneg n)
  exact le_add_of_nonneg_right (hnonneg N)

private noncomputable def weight (n : ℕ) (s : ℂ) : ℂ := (n : ℂ) ^ (-s)

private noncomputable def pair (n : ℕ) (s : ℂ) : ℂ :=
  (spike n : ℂ) * (weight n s - weight (n + 1) s) + (marker n : ℂ) * weight (n + 1) s

private noncomputable def continuation (s : ℂ) : ℂ := ∑' n, pair n s

/-- A cutoff leaves the paired terms up to the previous index and at most
one positive term from an incomplete pair. -/
private lemma partialSum_eq (s : ℂ) (N : ℕ) :
    S_mo_489035.partialSum coeff s (N + 1) =
      (∑ n ∈ Finset.range N, pair n s) + (spike N : ℂ) * weight N s := by
  change ∑ n ∈ Finset.range (N + 1), (coeff n : ℂ) * weight n s = _
  induction N with
  | zero => simp [coeff, spike, indicator_of_notMem zero_not_mem]
  | succ N ih =>
    rw [Finset.sum_range_succ (fun n => (coeff n : ℂ) * weight n s), ih,
      Finset.sum_range_succ (fun n => pair n s), coeff, pair]
    push_cast
    ring

private lemma norm_nat_mul_weight {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖(n : ℂ) * weight n s‖ = (n : ℝ) ^ (1 - s.re) := by
  rw [weight, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hn,
    Complex.neg_re, sub_eq_add_neg, Real.rpow_add (Nat.cast_pos.mpr hn), Real.rpow_one]

private lemma norm_adjacent_sub {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (by rintro rfl; simp at hs)
  have hle : x ≤ x + 1 := by linarith
  rw [norm_sub_rev]
  have h := (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => (t : ℂ) ^ (-s))
    (f' := fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1))
    (C := ‖s‖ * x ^ (-s.re - 1))
    (fun t ht => (hasDerivAt_ofReal_cpow_const (hx.trans_le ht.1).ne' hs0).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans_le ht.1)]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith))
        (norm_nonneg s))
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
  simpa using h

private noncomputable def majorant (δ C : ℝ) : ℕ → ℝ :=
  (range power).indicator fun n => C * (n : ℝ) ^ (-δ)

private lemma summable_majorant {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    Summable (majorant δ C) := by
  apply (summable_indicator_iff _).mpr
  have hq : (2 : ℝ) ^ (-δ) < 1 := by
    calc
      (2 : ℝ) ^ (-δ) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hgeo := summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) (-δ)) hq
  have hmul := (hgeo.mul_left ((2 : ℝ) ^ (-δ))).mul_left C
  have hbase (j : ℕ) : (power j : ℝ) ^ (-δ) = ((2 : ℝ) ^ (-δ)) ^ (j + 1) := by
    simp only [power, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  change Summable (fun j => C * (power j : ℝ) ^ (-δ))
  simpa only [hbase, pow_succ'] using hmul

private lemma norm_pair_le {n : ℕ} {s : ℂ} {δ C : ℝ}
    (hδ : 0 < δ) (hσ : δ ≤ s.re) (hC : ‖s‖ + 1 ≤ C) :
    ‖pair n s‖ ≤ majorant δ C n := by
  by_cases hn : n ∈ range power
  · have hn0 : 0 < n := by obtain ⟨j, rfl⟩ := hn; exact power_pos j
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hs : 0 < s.re := hδ.trans_le hσ
    have hdiff : ‖weight n s - weight (n + 1) s‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
      simpa [weight] using norm_adjacent_sub hnR hs
    have hnext : ‖weight (n + 1) s‖ ≤ (n : ℝ) ^ (-s.re) := by
      rw [weight, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.neg_re]
      exact Real.rpow_le_rpow_of_nonpos hnR (by exact_mod_cast Nat.le_succ n) (by linarith)
    have hpow : (n : ℝ) * (n : ℝ) ^ (-s.re - 1) = (n : ℝ) ^ (-s.re) := by
      rw [mul_comm, ← Real.rpow_add_one hnR.ne']
      congr 1
      ring
    simp only [pair, spike, marker, majorant, indicator_of_mem hn, Complex.ofReal_natCast,
      Complex.ofReal_one, one_mul]
    calc
      _ ≤ (n : ℝ) * ‖weight n s - weight (n + 1) s‖ + ‖weight (n + 1) s‖ := by
        simpa only [norm_mul, Complex.norm_natCast] using
          norm_add_le ((n : ℂ) * (weight n s - weight (n + 1) s)) (weight (n + 1) s)
      _ ≤ (n : ℝ) * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) + (n : ℝ) ^ (-s.re) :=
        add_le_add (mul_le_mul_of_nonneg_left hdiff hnR.le) hnext
      _ = (‖s‖ + 1) * (n : ℝ) ^ (-s.re) := by rw [mul_left_comm, hpow, add_mul, one_mul]
      _ ≤ C * (n : ℝ) ^ (-δ) :=
        mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn0) (by linarith))
          (Real.rpow_nonneg hnR.le _) (by linarith [norm_nonneg s])
  · simp [pair, spike, marker, majorant, hn]

private lemma term_differentiable {n : ℕ} (hn : n ≠ 0) : Differentiable ℂ (weight n) :=
  differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))

private lemma pair_differentiable (n : ℕ) : Differentiable ℂ (pair n) := by
  by_cases hn : n = 0
  · subst n
    have hpair : pair 0 = fun _ => 0 := by
      funext s
      simp [pair, marker, spike, indicator_of_notMem zero_not_mem]
    rw [hpair]
    exact differentiable_const _
  · have hnext := term_differentiable (Nat.succ_ne_zero n)
    exact ((differentiable_const _).mul ((term_differentiable hn).sub hnext)).add
      ((differentiable_const _).mul hnext)

private lemma continuation_differentiable :
    DifferentiableOn ℂ continuation {s : ℂ | 0 < s.re} := by
  intro s hs
  change 0 < s.re at hs
  let δ : ℝ := s.re / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hmem : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hd : DifferentiableOn ℂ continuation (Metric.ball s δ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_majorant hδ (‖s‖ + δ + 1)) (fun n => (pair_differentiable n).differentiableOn)
      Metric.isOpen_ball ?_
    intro n z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hre := (abs_le.mp (Complex.abs_re_le_norm (z - s))).1
    rw [Complex.sub_re] at hre
    have hnorm := norm_le_insert' z s
    exact norm_pair_le hδ (by dsimp [δ] at *; linarith) (by linarith)
  exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableWithinAt

private lemma tendsto_partialSum (s : ℂ) (hs : 1 < s.re) :
    Tendsto (S_mo_489035.partialSum coeff s) atTop (𝓝 (continuation s)) := by
  have hσ : 0 < s.re := by linarith
  have hsum : Summable (fun n => pair n s) :=
    Summable.of_norm_bounded (summable_majorant hσ (‖s‖ + 1))
      (fun n => norm_pair_le hσ le_rfl le_rfl)
  have hrest : Tendsto (fun N => (spike N : ℂ) * weight N s) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_sub] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hpow
    by_cases hn : n ∈ range power
    · have hn0 : 0 < n := by obtain ⟨j, rfl⟩ := hn; exact power_pos j
      rw [spike, indicator_of_mem hn, Complex.ofReal_natCast, norm_nat_mul_weight hn0]
    · simpa [spike, indicator_of_notMem hn] using Real.rpow_nonneg (Nat.cast_nonneg n) (1 - s.re)
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [partialSum_eq, continuation, add_zero] using hsum.hasSum.tendsto_sum_nat.add hrest

private lemma not_tendsto_partialSum (s : ℂ) (hs : s.re ≤ 1) :
    ¬ ∃ L : ℂ, Tendsto (S_mo_489035.partialSum coeff s) atTop (𝓝 L) := by
  rintro ⟨L, h⟩
  have hzero : Tendsto (fun n => (coeff n : ℂ) * weight n s) atTop (𝓝 0) := by
    simpa [S_mo_489035.partialSum, weight, Finset.sum_range_succ, Function.comp_def] using
      (h.comp (tendsto_add_atTop_nat 1)).sub h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero 1 zero_lt_one
  have hsmall := hN (power N) (power_strictMono.id_le N)
  rw [dist_zero_right, coeff_power, Complex.ofReal_natCast, norm_nat_mul_weight (power_pos N)]
    at hsmall
  exact hsmall.not_ge (Real.one_le_rpow (by exact_mod_cast power_pos N) (by linarith))

end OMA.P489035

open OMA.P489035 in
theorem OMA.solution : type_of% @OMA.S_mo_489035.main := by
  exact ⟨coeff, continuation, rfl, sum_coeff_tendsto, tendsto_partialSum,
    not_tendsto_partialSum, continuation_differentiable⟩
