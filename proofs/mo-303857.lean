import OMAStatements.S_mo_303857

open Filter Set OMA.S_mo_303857
open scoped Topology

private theorem hasDerivAt_positiveSquare (x : ℝ) :
    HasDerivAt positiveSquare (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    simp [positiveSquare, max_eq_right hy.le]
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    -- At zero the difference quotient is the positive part.
    have hc : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
    have ht : Tendsto (fun t : ℝ => max t 0) (𝓝 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := 0)).tendsto
    refine (ht.mono_left nhdsWithin_le_nhds).congr fun y => ?_
    by_cases hy : 0 < y
    · simp [slope_def_field, positiveSquare, max_eq_left hy.le, pow_two, hy.ne']
    · simp [slope_def_field, positiveSquare, max_eq_right (le_of_not_gt hy)]
  · rw [max_eq_left hx.le]
    have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with y hy
    simp [positiveSquare, max_eq_left hy.le]

private theorem hasDerivAt_bump (x : ℝ) :
    HasDerivAt bump (-4 * x * max (1 - x ^ 2) 0) x := by
  have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hcoeff : (2 * max (1 - x ^ 2) 0) * -(2 * x) = -4 * x * max (1 - x ^ 2) 0 := by
    ring
  rw [← hcoeff]
  change HasDerivAt (positiveSquare ∘ fun y : ℝ => 1 - y ^ 2) _ x
  exact (hasDerivAt_positiveSquare (1 - x ^ 2)).comp x (h.const_sub 1)

private theorem dyadicCenter_pos (n : ℕ) : 0 < dyadicCenter n :=
  pow_pos (by norm_num) n

private theorem dyadicCenter_succ (n : ℕ) :
    dyadicCenter (n + 1) = (1 / 2 : ℝ) * dyadicCenter n := by
  rw [dyadicCenter, pow_succ, dyadicCenter, mul_comm]

private theorem dyadicCenter_antitone : Antitone dyadicCenter :=
  antitone_nat_of_succ_le fun n => by
    rw [dyadicCenter_succ]
    linarith [dyadicCenter_pos n]

private theorem dyadicCenter_le_half {n m : ℕ} (h : n < m) :
    dyadicCenter m ≤ (1 / 2 : ℝ) * dyadicCenter n := by
  rw [← dyadicCenter_succ]
  exact dyadicCenter_antitone (Nat.succ_le_of_lt h)

private theorem bump_factor_bound (z : ℝ) : |z| * max (1 - z ^ 2) 0 ≤ 1 := by
  by_cases hz : 1 - z ^ 2 ≤ 0
  · simp [max_eq_right hz]
  · have habs : |z| ≤ 1 := (sq_le_one_iff_abs_le_one z).1 (by linarith)
    have hmax : max (1 - z ^ 2) 0 ≤ 1 :=
      max_le (by linarith [sq_nonneg z]) zero_le_one
    simpa only [mul_one] using mul_le_mul habs hmax (le_max_right _ _) zero_le_one

theorem OMA.solution : type_of% @OMA.S_mo_303857.main := by
  refine ⟨hasDerivAt_bump, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    norm_num [scaledBump, (dyadicCenter_pos n).ne', bump, positiveSquare]
  · intro n m hnm
    linarith [dyadicCenter_le_half hnm, dyadicCenter_pos n]
  · intro n m
    let z := 8 * ((3 / 4 : ℝ) * dyadicCenter n / dyadicCenter m - 1)
    change (max (1 - z ^ 2) 0) ^ 2 = 0
    have hout : 1 ≤ |z| := by
      rcases lt_or_ge n m with hnm | hmn
      · have hratio : (9 / 8 : ℝ) ≤ (3 / 4 : ℝ) * dyadicCenter n / dyadicCenter m :=
          (le_div_iff₀ (dyadicCenter_pos m)).2 (by
            linarith [dyadicCenter_le_half hnm, dyadicCenter_pos n])
        have hle : 1 ≤ z := by
          dsimp [z]
          linarith
        exact hle.trans (le_abs_self z)
      · have hratio : (3 / 4 : ℝ) * dyadicCenter n / dyadicCenter m ≤ (7 / 8 : ℝ) :=
          (div_le_iff₀ (dyadicCenter_pos m)).2 (by
            linarith [dyadicCenter_antitone hmn, dyadicCenter_pos m])
        have hle : 1 ≤ -z := by
          dsimp [z]
          linarith
        exact hle.trans (neg_le_abs z)
    have hsq := (one_le_sq_iff_one_le_abs z).2 hout
    simp [max_eq_right (sub_nonpos.mpr hsq)]
  · intro a n x z d
    constructor
    · have hz : HasDerivAt (fun y : ℝ => 8 * (y / dyadicCenter n - 1))
          (8 * (1 / dyadicCenter n)) x :=
        (((hasDerivAt_id x).div_const (dyadicCenter n)).sub_const 1).const_mul 8
      have hd : (a * dyadicCenter n) *
          ((-4 * z * max (1 - z ^ 2) 0) * (8 * (1 / dyadicCenter n))) = d := by
        dsimp only [d]
        field_simp [(dyadicCenter_pos n).ne']
      rw [← hd]
      exact ((hasDerivAt_bump z).comp x hz).const_mul (a * dyadicCenter n)
    · calc
        |d| = (32 * |a|) * (|z| * max (1 - z ^ 2) 0) := by
          dsimp only [d]
          norm_num [abs_mul, abs_of_nonneg (le_max_right (1 - z ^ 2) 0)]
          ring
        _ ≤ 32 * |a| := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (bump_factor_bound z)
              (mul_nonneg (by norm_num) (abs_nonneg a))
  · intro f hf hgap ε hε hfreq hdiff
    have hcenters : Tendsto dyadicCenter atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpunctured (c : ℝ) (hc : 0 < c) :
        Tendsto (fun n => c * dyadicCenter n) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa only [mul_zero] using hcenters.const_mul c
      · simpa only [mem_compl_iff, mem_singleton_iff] using
          (mul_pos hc (dyadicCenter_pos n)).ne'
    have hslope := hdiff.hasDerivAt.tendsto_slope
    have hgap_slope : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (deriv f 0)) :=
      (hslope.comp (hpunctured (3 / 4) (by norm_num))).congr fun n => by
        simp [Function.comp_apply, slope_def_field, hf, hgap n]
    have hderiv : deriv f 0 = 0 := tendsto_nhds_unique hgap_slope tendsto_const_nhds
    have hcenter_punctured : Tendsto dyadicCenter atTop (𝓝[≠] 0) := by
      simpa only [one_mul] using hpunctured 1 zero_lt_one
    have hquot : Tendsto (fun n => f (dyadicCenter n) / dyadicCenter n) atTop (𝓝 0) := by
      simpa only [Function.comp_def, slope_def_field, hf, sub_zero, hderiv] using
        hslope.comp hcenter_punctured
    have habs : Tendsto (fun n => |f (dyadicCenter n) / dyadicCenter n|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hquot.abs
    exact hfreq ((habs.eventually_lt_const hε).mono fun _ hn => not_le.mpr hn)
