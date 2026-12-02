import OMAStatements.S_mo_166285

open Filter
open scoped Topology
open OMA.S_mo_166285

private theorem radius_admissible (a : ℕ → ℝ) (n : ℕ) :
    ∀ k > n, |a k| * (2 * (radius a n : ℝ)) ^ k ≤ 1 := by
  classical
  let s := (Finset.range (n + 1)).filter fun r : ℕ =>
    ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1
  have hzero : 0 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
    intro k hk
    have hk0 : k ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hk)
    simp [hk0]
  obtain ⟨r, hr, hmax⟩ := s.exists_mem_eq_sup ⟨0, hzero⟩ id
  change radius a n = r at hmax
  rw [hmax]
  exact (Finset.mem_filter.mp hr).2

private theorem radius_tendsto_atTop (a : ℕ → ℝ)
    (ha : ∀ x : ℝ, Summable fun k => a k * x ^ k) :
    Tendsto (radius a) atTop atTop := by
  classical
  refine tendsto_atTop.mpr fun r => ?_
  have hsmall := ((ha (2 * (r : ℝ))).abs.tendsto_atTop_zero).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  filter_upwards [eventually_ge_atTop (max r N)] with n hn
  unfold radius
  apply Finset.le_sup (f := id)
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
  intro k hk
  have hb : 0 ≤ 2 * (r : ℝ) := by positivity
  simpa only [abs_mul, abs_pow, abs_of_nonneg hb] using (hN k (by omega)).le

/-- adapted from `section_error` in proofs/opg-criterion-for-boundedness-of-power-series.lean -/
private theorem approximation_error (a : ℕ → ℝ) (n : ℕ)
    (ha : ∀ x : ℝ, Summable fun k => a k * x ^ k) :
    ‖(∑' k, a k * (radius a n : ℝ) ^ k) - approximation a n‖ ≤ (1 / 2 : ℝ) ^ n := by
  let x : ℝ := radius a n
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hterm (k : ℕ) (hk : k > n) : ‖a k * x ^ k‖ ≤ (1 / 2 : ℝ) ^ k := by
    calc
      ‖a k * x ^ k‖ = (|a k| * (2 * x) ^ k) * (1 / 2 : ℝ) ^ k := by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx, mul_assoc, ← mul_pow]
        congr 2
        ring
      _ ≤ (1 / 2 : ℝ) ^ k := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (radius_admissible a n k hk)
            (show 0 ≤ (1 / 2 : ℝ) ^ k by positivity)
  have hsplit := (ha x).sum_add_tsum_nat_add (n + 1)
  have htail : (∑' k, a k * x ^ k) - approximation a n =
      ∑' j, a (j + (n + 1)) * x ^ (j + (n + 1)) := by
    unfold approximation
    change (∑' k, a k * x ^ k) - (∑ k ∈ Finset.range (n + 1), a k * x ^ k) = _
    linarith
  change ‖(∑' k, a k * x ^ k) - approximation a n‖ ≤ _
  rw [htail]
  have hg := (summable_nat_add_iff (n + 1)).2 summable_geometric_two
  have hc : Summable (fun j : ℕ => ‖a (j + (n + 1)) * x ^ (j + (n + 1))‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => hterm _ (by omega)
  calc
    _ ≤ ∑' j, ‖a (j + (n + 1)) * x ^ (j + (n + 1))‖ := norm_tsum_le_tsum_norm hc
    _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (n + 1)) :=
      hc.tsum_le_tsum (fun j => hterm _ (by omega)) hg
    _ = _ := by simp only [pow_add, tsum_mul_right, tsum_geometric_two, pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  intro a L ha hL
  have hr : Tendsto (fun n => (radius a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (radius_tendsto_atTop a ha)
  have hs := hL.comp hr
  have he : Tendsto (fun n => (∑' k, a k * (radius a n : ℝ) ^ k) - approximation a n)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => approximation_error a n ha)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using hs.sub he
