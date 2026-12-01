import OMAStatements.S_mo_201098

open Filter Set
open scoped Topology

namespace OMA.S_mo_201098

private noncomputable def center (b t : ℝ) : ℝ :=
  ∑' m : ℕ, t ^ m / (m.factorial * (1 + b ^ m))

private theorem center_term_bound {b : ℝ} (hb : 0 ≤ b) (t : ℝ) (m : ℕ) :
    ‖t ^ m / (m.factorial * (1 + b ^ m))‖ ≤ ‖t ^ m / m.factorial‖ := by
  have h : 1 ≤ 1 + b ^ m := le_add_of_nonneg_right (pow_nonneg hb m)
  rw [← div_div, norm_div, Real.norm_of_nonneg (zero_le_one.trans h)]
  exact div_le_self (norm_nonneg _) h

private theorem center_summable {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    Summable (fun m : ℕ => t ^ m / (m.factorial * (1 + b ^ m))) := by
  exact Summable.of_norm_bounded (Real.summable_pow_div_factorial t).norm
    (center_term_bound hb t)

-- The exponential series is adapted from `OMA.solution` in mo-405699.lean.
private theorem exp_series (t : ℝ) :
    HasSum (fun m : ℕ => t ^ m / m.factorial) (Real.exp t) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t

private theorem center_add {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    center b t + center b (b * t) = Real.exp t := by
  unfold center
  rw [← (center_summable hb t).tsum_add (center_summable hb (b * t)),
    ← (exp_series t).tsum_eq]
  apply tsum_congr
  intro m
  have hm : (0 : ℝ) < m.factorial := by positivity
  have hb' : 0 < 1 + b ^ m := by positivity
  rw [mul_pow]
  field_simp [hm.ne', hb'.ne']

private theorem center_continuousAt_zero {b : ℝ} (hb : 0 ≤ b) :
    ContinuousAt (center b) 0 := by
  have hcont : ContinuousOn (center b) (Icc (-1) 1) := by
    apply continuousOn_tsum
      (u := fun m : ℕ => (1 : ℝ) ^ m / m.factorial)
      (fun m => by fun_prop) (Real.summable_pow_div_factorial 1)
    intro m t ht
    refine (center_term_bound hb t m).trans ?_
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) m) (Nat.cast_nonneg _)
  exact hcont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))

private theorem center_zero (b : ℝ) : center b 0 = 1 / 2 := by
  unfold center
  rw [tsum_eq_single 0]
  · norm_num
  · intro m hm
    simp [zero_pow hm]

-- The bound `k < 2^k` is adapted from `lt_pow_470620` in mo-470620.lean.
private theorem f_summable {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * x ^ (2 ^ k)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hx.1.le hx.2) fun k => ?_
  rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg hx.1.le]
  exact pow_le_pow_of_le_one hx.1.le hx.2.le (Nat.lt_pow_self (by norm_num : 1 < 2)).le

private theorem f_add_sq {x : ℝ} (hx : x ∈ Ioo 0 1) :
    f x + f (x ^ 2) = x := by
  have h := (f_summable hx).tsum_eq_zero_add
  have hshift : (fun k : ℕ => (-1 : ℝ) ^ (k + 1) * x ^ (2 ^ (k + 1))) =
      fun k : ℕ => -((-1 : ℝ) ^ k * (x ^ 2) ^ (2 ^ k)) := by
    funext k
    simp only [pow_succ' (-1 : ℝ), pow_succ' (2 : ℕ), pow_mul, neg_mul, one_mul]
  simp only [pow_zero, pow_one, one_mul, hshift, tsum_neg] at h
  change f x = x + -f (x ^ 2) at h
  linarith

private theorem d_sq {x : ℝ} (hx : x ∈ Ioo 0 1) : d (x ^ 2) = -d x := by
  have hg : g x + g (x ^ 2) = x := by
    change center 2 (Real.log x) + center 2 (Real.log (x ^ 2)) = x
    rw [Real.log_pow, Nat.cast_ofNat, center_add (by norm_num : (0 : ℝ) ≤ 2),
      Real.exp_log hx.1]
  unfold d
  linarith [f_add_sq hx]

-- Squaring corresponds to increasing the iteration height by one.
private noncomputable def height (x t : ℝ) : ℝ := x ^ ((2 : ℝ) ^ t)

private theorem height_mem {x : ℝ} (hx : x ∈ Ioo 0 1) (t : ℝ) :
    height x t ∈ Ioo 0 1 := by
  refine ⟨Real.rpow_pos_of_pos hx.1 _, ?_⟩
  simpa only [height, Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_gt hx.1 hx.2
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) t)

private theorem height_range {x : ℝ} (hx : x ∈ Ioo 0 1) :
    range (height x) = Ioo 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact height_mem hx t
  · intro y hy
    have hlogx : Real.log x < 0 := Real.log_neg hx.1 hx.2
    have hlogy : Real.log y < 0 := Real.log_neg hy.1 hy.2
    refine ⟨Real.logb 2 (Real.log y / Real.log x), ?_⟩
    have h : Real.log x * (Real.log y / Real.log x) = Real.log y := by
      field_simp [hlogx.ne]
    rw [height, Real.rpow_logb (by norm_num) (by norm_num) (div_pos_of_neg_of_neg hlogy hlogx),
      Real.rpow_def_of_pos hx.1, h, Real.exp_log hy.1]

private theorem height_nat (x : ℝ) (n : ℕ) :
    height x (n : ℝ) = x ^ (2 ^ n : ℕ) := by
  unfold height
  rw [Real.rpow_natCast, ← Real.rpow_natCast x (2 ^ n)]
  norm_cast

private theorem height_add_one {x : ℝ} (hx : x ∈ Ioo 0 1) (t : ℝ) :
    height x (t + 1) = height x t ^ 2 := by
  unfold height
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_mul hx.1.le]
  exact Real.rpow_natCast _ 2

private theorem height_image {x c : ℝ} (hx : x ∈ Ioo 0 1) (hc : 0 ≤ c) :
    height x '' Icc 0 c = Icc (height x c) x := by
  have hcont : Continuous (height x) :=
    (Real.continuous_const_rpow hx.1.ne').comp
      (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0))
  have hanti : Antitone (height x) := by
    intro t u htu
    apply (Real.strictAnti_rpow_of_base_lt_one hx.1 hx.2).antitone
    exact (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).monotone htu
  have h := hcont.continuousOn.image_Icc_of_antitoneOn hc (hanti.antitoneOn _)
  simpa only [height, Real.rpow_zero, Real.rpow_one] using h

private theorem image_eq_of_periodic_height {x c : ℝ} (hx : x ∈ Ioo 0 1) (hc : 0 < c)
    (F : ℝ → ℝ) (hp : Function.Periodic (F ∘ height x) c) :
    F '' Icc (height x c) x = F '' Ioo 0 1 := by
  rw [← height_image hx hc.le, image_image, ← height_range hx, ← range_comp]
  simpa only [zero_add, Function.comp_def] using hp.image_Icc hc 0

private theorem d_height_antiperiodic {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Function.Antiperiodic (d ∘ height x) 1 := by
  intro t
  simpa only [Function.comp_apply, height_add_one hx] using d_sq (height_mem hx t)

private theorem abs_image {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (fun y => |d y|) '' Icc (x ^ 2) x = (fun y => |d y|) '' Ioo 0 1 := by
  have hp : Function.Periodic ((fun y => |d y|) ∘ height x) 1 := by
    intro t
    change |d (height x (t + 1))| = |d (height x t)|
    rw [height_add_one hx, d_sq (height_mem hx t), abs_neg]
  have h := image_eq_of_periodic_height hx zero_lt_one (fun y => |d y|) hp
  have h1 : height x 1 = x ^ 2 := by simpa using height_nat x 1
  rwa [h1] at h

private theorem signed_image {x : ℝ} (hx : x ∈ Ioo 0 1) :
    d '' Icc (x ^ 4) x = d '' Ioo 0 1 := by
  have hp : Function.Periodic (d ∘ height x) 2 := by
    simpa only [mul_one] using (d_height_antiperiodic hx).periodic_two_mul
  have h := image_eq_of_periodic_height hx zero_lt_two d hp
  have h2 : height x 2 = x ^ 4 := by simpa using height_nat x 2
  rwa [h2] at h

private theorem abel_limit {b x : ℝ} (hb : 1 < b) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun r : ℝ => ∑' h : ℕ, (-1 : ℝ) ^ h * x ^ ((b ^ h)⁻¹) * r ^ h)
      (nhdsWithin 1 (Iio 1)) (nhds (x - gb b x)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  let t (h : ℕ) : ℝ := (b ^ h)⁻¹ * Real.log x
  let z (h : ℕ) : ℝ := x ^ ((b ^ h)⁻¹)
  have ht0 : t 0 = Real.log x := by simp [t]
  have ht_next (h : ℕ) : b * t (h + 1) = t h := by
    dsimp only [t]
    rw [pow_succ]
    field_simp [hb0.ne']
  have hz_exp (h : ℕ) : z h = Real.exp (t h) := by
    simp only [z, t, Real.rpow_def_of_pos hx.1, mul_comm]
  have hz_mem (h : ℕ) : z h ∈ Ioo 0 1 := by
    rw [hz_exp]
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    exact mul_neg_of_pos_of_neg (by positivity : 0 < (b ^ h)⁻¹) (Real.log_neg hx.1 hx.2)
  -- The nonconstant part of the inverse-iterate series telescopes.
  let a (h : ℕ) : ℝ := center b (b * t h) - 1 / 2
  have hza (h : ℕ) : z h - 1 = a h + a (h + 1) := by
    rw [hz_exp]
    dsimp only [a]
    rw [ht_next]
    linarith [center_add hb0.le (t h)]
  have ha0 : a 0 = x - gb b x - 1 / 2 := by
    dsimp only [a]
    rw [ht0]
    change center b (b * Real.log x) - 1 / 2 = x - center b (Real.log x) - 1 / 2
    linarith [(center_add hb0.le (Real.log x)).trans (Real.exp_log hx.1)]
  have htlim : Tendsto t atTop (𝓝 0) := by
    have hinv : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
    simpa only [t, inv_pow, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hb0.le) hinv).mul_const (Real.log x)
  have halim : Tendsto a atTop (𝓝 0) := by
    have ht' : Tendsto (fun h => b * t h) atTop (𝓝 0) := by
      simpa only [mul_zero] using htlim.const_mul b
    have hc := (center_continuousAt_zero hb0.le).tendsto.comp ht'
    simpa only [a, Function.comp_def, center_zero, sub_self] using hc.sub_const (1 / 2 : ℝ)
  let p (h : ℕ) : ℝ := (-1 : ℝ) ^ h * a h
  have hplim : Tendsto p atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (tendsto_zero_iff_norm_tendsto_zero.mp halim).congr fun h => ?_
    simp [p, norm_mul, norm_pow]
  let c (h : ℕ) : ℝ := (-1 : ℝ) ^ h * (z h - 1)
  have hcpartial : Tendsto (fun n => ∑ h ∈ Finset.range n, c h) atTop
      (𝓝 (x - gb b x - 1 / 2)) := by
    have hp0 : p 0 = x - gb b x - 1 / 2 := by simp [p, ha0]
    have h := hplim.const_sub (p 0)
    rw [sub_zero, hp0] at h
    refine h.congr fun n => ?_
    rw [← hp0, ← Finset.sum_range_sub' p]
    refine Finset.sum_congr rfl fun h _ => ?_
    change p h - p (h + 1) = (-1 : ℝ) ^ h * (z h - 1)
    rw [hza]
    simp only [p, pow_succ]
    ring
  have hab := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hcpartial
  have hgeom : Tendsto (fun r : ℝ => (1 + r)⁻¹) (𝓝[<] 1) (𝓝 (1 / 2)) := by
    have hcont : ContinuousAt (fun r : ℝ => (1 + r)⁻¹) 1 := by
      exact (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    norm_num [one_div] at h ⊢
    exact h
  have h := hab.add hgeom
  rw [sub_add_cancel] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hcs : Summable (fun h => c h * r ^ h) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hr.1.le hr.2) fun h => ?_
    simp only [c, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg hr.1.le]
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hz_mem h).2.le)]
    exact mul_le_of_le_one_left (pow_nonneg hr.1.le _) (by linarith [(hz_mem h).1])
  have hgr : |(-r)| < 1 := by simpa only [abs_neg, abs_of_pos hr.1] using hr.2
  have hgs : Summable (fun h : ℕ => (-r) ^ h) :=
    summable_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs] using hgr)
  have hgeq : (1 + r)⁻¹ = ∑' h : ℕ, (-r) ^ h := by
    rw [tsum_geometric_of_abs_lt_one hgr, sub_neg_eq_add]
  change (∑' h, c h * r ^ h) + (1 + r)⁻¹ = ∑' h, (-1 : ℝ) ^ h * z h * r ^ h
  rw [hgeq, ← hcs.tsum_add hgs]
  apply tsum_congr
  intro h
  rw [show -r = (-1) * r by ring, mul_pow]
  dsimp only [c]
  ring

end OMA.S_mo_201098

theorem OMA.solution : type_of% @OMA.S_mo_201098.main := by
  exact ⟨fun _ hx => OMA.S_mo_201098.d_sq hx, fun _ hx => OMA.S_mo_201098.abs_image hx,
    fun _ hx => OMA.S_mo_201098.signed_image hx, fun _ hb _ hx => OMA.S_mo_201098.abel_limit hb hx⟩
