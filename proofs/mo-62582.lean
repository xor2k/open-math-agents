import OMAStatements.S_mo_62582

open Filter
open scoped Topology

namespace OMA
open S_mo_62582

private noncomputable def cubeWeight (q : ℝ) : ℝ := Real.sqrt 2 + q ^ 3

private noncomputable def radiusFactor (q : ℝ) : ℝ :=
  (Real.sqrt 2 + q) / cubeWeight q

private theorem cubeWeight_pos {q : ℝ} (hq : 0 ≤ q) : 0 < cubeWeight q := by
  unfold cubeWeight
  positivity

private theorem cubeWeight_continuous : Continuous cubeWeight := by
  unfold cubeWeight
  fun_prop

private theorem radiusFactor_continuousAt {q : ℝ} (hq : 0 ≤ q) :
    ContinuousAt radiusFactor q := by
  exact (continuous_const.add continuous_id).continuousAt.div
    cubeWeight_continuous.continuousAt (cubeWeight_pos hq).ne'

private theorem u_pos {k : ℝ} (hk : 1 < k) : 0 < u k := by
  apply Real.sqrt_pos.mpr
  nlinarith

private theorem v_pos {k : ℝ} (hk : 1 < k) : 0 < v k := by
  apply Real.sqrt_pos.mpr
  nlinarith

/-- The common sum of inverse square roots cancels in the formula for the value. -/
private theorem parametrization {k : ℝ} (hk : 1 < k) :
    radius k = u k ^ 2 * radiusFactor (u k / v k) / k + k ∧
    value k = k * cubeWeight (u k / v k) / u k ^ 3 := by
  have hu := u_pos hk
  have hv := v_pos hk
  have hn : 0 < Real.sqrt 2 / u k + 1 / v k := by positivity
  have hweight : 0 < cubeWeight (u k / v k) := cubeWeight_pos (by positivity)
  have hscale :
      (Real.sqrt 2 / u k ^ 3 + 1 / v k ^ 3) =
        cubeWeight (u k / v k) / u k ^ 3 := by
    unfold cubeWeight
    field_simp [hu.ne', hv.ne']
  constructor
  · have hquot : (Real.sqrt 2 / u k + 1 / v k) /
        (Real.sqrt 2 / u k ^ 3 + 1 / v k ^ 3) =
        u k ^ 2 * radiusFactor (u k / v k) := by
      rw [hscale]
      unfold radiusFactor
      field_simp [hu.ne', hv.ne', hweight.ne']
    unfold radius
    rw [hquot]
  · unfold value
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    change (Real.sqrt 2 / u k + 1 / v k) / (radius k - k) =
      k * cubeWeight (u k / v k) / u k ^ 3
    have hgap : radius k - k =
        (Real.sqrt 2 / u k + 1 / v k) /
          (Real.sqrt 2 / u k ^ 3 + 1 / v k ^ 3) / k := by
      unfold radius
      ring
    rw [hgap, mul_div_assoc, ← hscale, div_div_eq_mul_div, div_div_eq_mul_div,
      mul_assoc, mul_div_cancel_left₀ _ hn.ne']

/-- The factor of `u k ^ 2` in the radius minus one. -/
private noncomputable def nearFactor (k : ℝ) : ℝ :=
  1 / (k + 1) + radiusFactor (u k / v k) / k

private theorem ratio_limit_at_one : Tendsto (fun k => u k / v k) (𝓝 (1 : ℝ)) (𝓝 0) := by
  have hu : Continuous u := by unfold u; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  have hu1 : u 1 = 0 := by norm_num [u]
  have hv1 : v 1 = 1 := by norm_num [v]
  have huv := (hu.tendsto 1).div (hv.tendsto 1) (by rw [hv1]; norm_num)
  change Tendsto (fun k => u k / v k) _ _ at huv
  simpa [hu1, hv1] using huv

private theorem nearFactor_limit : Tendsto nearFactor (𝓝[>] 1) (𝓝 (3 / 2)) := by
  have hr0 : radiusFactor 0 = 1 := by
    have hs : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
    simp [radiusFactor, cubeWeight, hs]
  have hr := (radiusFactor_continuousAt (le_refl (0 : ℝ))).tendsto.comp ratio_limit_at_one
  rw [hr0] at hr
  have hid : Tendsto (fun k : ℝ => k) (𝓝 1) (𝓝 1) := tendsto_id
  have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div
    (hid.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
  have hh := hinv.add (hr.div hid one_ne_zero)
  rw [show (1 / (1 + 1) + 1 / 1 : ℝ) = 3 / 2 by norm_num] at hh
  exact hh.mono_left nhdsWithin_le_nhds

private theorem near_limit :
    Tendsto (fun k => value k * (radius k - 1) * Real.sqrt (radius k - 1)) (𝓝[>] 1)
      (𝓝 (Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2))) := by
  have hq := ratio_limit_at_one.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hw := (cubeWeight_continuous.tendsto 0).comp hq
  have hid : Tendsto (fun k : ℝ => k) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn := nearFactor_limit
  have hlim := ((hid.mul hw).mul hn).mul hn.sqrt
  have hlim' : Tendsto (fun k => k * cubeWeight (u k / v k) * nearFactor k *
      Real.sqrt (nearFactor k)) (𝓝[>] 1)
      (𝓝 (Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2))) := by
    simpa [cubeWeight] using hlim
  refine hlim'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 1 < k)
  obtain ⟨hr, hf⟩ := parametrization hk
  have hu := u_pos hk
  have hu2 : u k ^ 2 = k ^ 2 - 1 := by
    exact Real.sq_sqrt (by nlinarith)
  have hk1 : k + 1 ≠ 0 := by linarith
  have hquot : u k ^ 2 / (k + 1) = k - 1 := by
    rw [hu2]
    apply (div_eq_iff hk1).2
    ring
  have hgap : radius k - 1 = u k ^ 2 * nearFactor k := by
    rw [hr, nearFactor, mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one, hquot]
    ring
  rw [hf, hgap, Real.sqrt_mul (sq_nonneg (u k)), Real.sqrt_sq hu.le]
  field_simp [hu.ne']

-- adapted from `clause5_Fk_eq` in proofs/mo-293913.lean
private theorem scaled_sqrt (c : ℝ) {k : ℝ} (hk : 0 < k) :
    Real.sqrt (c * k ^ 2 - 1) = k * Real.sqrt (c - (k⁻¹) ^ 2) := by
  have hdiv : Real.sqrt ((c * k ^ 2 - 1) / k ^ 2) =
      Real.sqrt (c * k ^ 2 - 1) / k := by
    rw [Real.sqrt_div' _ (sq_nonneg k), Real.sqrt_sq hk.le]
  have hscale : (c * k ^ 2 - 1) / k ^ 2 = c - (k⁻¹) ^ 2 := by
    field_simp [hk.ne']
  rw [hscale] at hdiv
  simpa only [mul_comm] using ((eq_div_iff hk.ne').mp hdiv).symm

private theorem weight_at_infinity :
    cubeWeight (1 / Real.sqrt 2) = 5 / (2 * Real.sqrt 2) := by
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs]
  unfold cubeWeight
  rw [div_pow, one_pow, hc]
  field_simp
  nlinarith

private theorem factor_at_infinity :
    radiusFactor (1 / Real.sqrt 2) = 6 / 5 := by
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [radiusFactor, weight_at_infinity]
  field_simp
  nlinarith

/-- Rescaling both radicals by the parameter gives finite, nonzero limits. -/
private theorem infinity_limit :
    Tendsto (fun k => value k * (radius k) ^ 2) atTop (𝓝 (121 / (10 * Real.sqrt 2))) := by
  let U (k : ℝ) := Real.sqrt (1 - (k⁻¹) ^ 2)
  let V (k : ℝ) := Real.sqrt (2 - (k⁻¹) ^ 2)
  have hi : Tendsto (fun k : ℝ => k⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hU : Tendsto U atTop (𝓝 1) := by
    simpa [U] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hi.pow 2)).sqrt
  have hV : Tendsto V atTop (𝓝 (Real.sqrt 2)) := by
    simpa [V] using ((tendsto_const_nhds (x := (2 : ℝ))).sub (hi.pow 2)).sqrt
  have hs : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hq : Tendsto (fun k => U k / V k) atTop (𝓝 (1 / Real.sqrt 2)) :=
    hU.div hV hs.ne'
  have hw := (cubeWeight_continuous.tendsto _).comp hq
  have hratio := (radiusFactor_continuousAt (show 0 ≤ 1 / Real.sqrt 2 by positivity)).tendsto.comp hq
  rw [weight_at_infinity] at hw
  rw [factor_at_infinity] at hratio
  have hR := ((hU.pow 2).mul hratio).add (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim := (hw.div (hU.pow 3) (by norm_num)).mul (hR.pow 2)
  have hlim' : Tendsto
      (fun k => cubeWeight (U k / V k) / U k ^ 3 *
        (U k ^ 2 * radiusFactor (U k / V k) + 1) ^ 2)
      atTop (𝓝 (121 / (10 * Real.sqrt 2))) := by
    convert hlim using 1
    congr 1
    norm_num
    ring
  refine hlim'.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with k hk
  have hk0 : 0 < k := by linarith
  obtain ⟨hr, hf⟩ := parametrization hk
  have hu : u k = k * U k := by
    simpa only [u, U, one_mul] using scaled_sqrt 1 hk0
  have hv : v k = k * V k := scaled_sqrt 2 hk0
  have hqk : u k / v k = U k / V k := by
    rw [hu, hv, mul_div_mul_left _ _ hk0.ne']
  have hUk : U k ≠ 0 := by
    intro hz
    have h := u_pos hk
    rw [hu, hz, mul_zero] at h
    exact (lt_irrefl _ h)
  rw [hf, hr, hqk, hu]
  field_simp [hk0.ne', hUk]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_62582.main := by
  exact ⟨OMA.near_limit, OMA.infinity_limit⟩
