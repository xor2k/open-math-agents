import OMAStatements.S_mo_344437

/-!
# Torus partition function of the c = 1 compact boson

Source: https://mathoverflow.net/questions/344437
Credit: @Kay0k1
-/

open Filter Topology ModularForm
open OMA.S_mo_344437

private lemma theta_summable {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2) := by
  have h := (summable_jacobiTheta₂_term_iff 0 (Complex.I * a)).mpr (by simpa using ha)
  have h' := h.norm
  refine h'.congr fun n => ?_
  rw [jacobiTheta₂_term, Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

private lemma theta_S {a : ℝ} (ha : 0 < a) : theta a = 1 / Real.sqrt a * theta (1 / a) := by
  unfold theta
  rw [Real.tsum_exp_neg_mul_int_sq ha, Real.sqrt_eq_rpow]
  congr 1
  refine tsum_congr fun n => ?_
  congr 1
  ring

private lemma eta_S {t : ℝ} (ht : 0 < t) :
    ‖eta (Complex.I * (1 / t : ℝ))‖ ^ 2 = t * ‖eta (Complex.I * t)‖ ^ 2 := by
  have hz : Complex.I * (t : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    show 0 < (Complex.I * (t : ℂ)).im
    simpa using ht
  have h := eta_comp_eq_csqrt_I_inv hz
  have harg : (-1 : ℂ) / (Complex.I * t) = Complex.I * ((1 / t : ℝ) : ℂ) := by
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    rw [Complex.I_sq]
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, harg] at h
  have hs : ∀ z : ℂ, z ≠ 0 → ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by
    intro z _
    rw [← norm_pow]
    unfold Complex.sqrt
    exact congrArg _ (by exact_mod_cast Complex.cpow_nat_inv_pow z two_ne_zero)
  have h1 : ‖Complex.sqrt Complex.I‖ ^ 2 = 1 := by
    rw [hs _ Complex.I_ne_zero, Complex.norm_I]
  have h2 : ‖Complex.sqrt (Complex.I * t)‖ ^ 2 = t := by
    rw [hs _ (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht.ne'))]
    simp [abs_of_pos ht]
  rw [h, norm_mul, norm_mul, norm_inv, mul_pow, mul_pow, inv_pow, h1, h2, inv_one, one_mul]

private lemma Z_S (R t : ℝ) (hR : 0 < R) (ht : 0 < t) : Z R (1 / t) = Z R t := by
  unfold Z
  rw [eta_S ht]
  have ha : 0 < 2 * t / R ^ 2 := by positivity
  have hb : 0 < t * R ^ 2 / 2 := by positivity
  have e1 : 2 * (1 / t) / R ^ 2 = 1 / (t * R ^ 2 / 2) := by field_simp
  have e2 : (1 / t) * R ^ 2 / 2 = 1 / (2 * t / R ^ 2) := by field_simp
  rw [e1, e2]
  have hA := theta_S ha
  have hB := theta_S hb
  have hprod : Real.sqrt (2 * t / R ^ 2) * Real.sqrt (t * R ^ 2 / 2) = t := by
    rw [← Real.sqrt_mul ha.le]
    have : 2 * t / R ^ 2 * (t * R ^ 2 / 2) = t ^ 2 := by field_simp
    rw [this, Real.sqrt_sq ht.le]
  have hsa : Real.sqrt (2 * t / R ^ 2) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsb : Real.sqrt (t * R ^ 2 / 2) ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have key : theta (2 * t / R ^ 2) * theta (t * R ^ 2 / 2) =
      theta (1 / (t * R ^ 2 / 2)) * theta (1 / (2 * t / R ^ 2)) / t := by
    rw [hA, hB]
    generalize theta (1 / (t * R ^ 2 / 2)) = Y
    generalize theta (1 / (2 * t / R ^ 2)) = X
    have hu : Real.sqrt (2 * t / R ^ 2) * Real.sqrt (t * R ^ 2 / 2) = t := hprod
    generalize Real.sqrt (2 * t / R ^ 2) = u at hu
    generalize Real.sqrt (t * R ^ 2 / 2) = v at hu
    rw [← hu]
    ring
  rw [key, div_div]

private lemma theta_tendsto : Tendsto theta atTop (𝓝 1) := by
  have h : Tendsto (fun a : ℝ => jacobiTheta (Complex.I * a) - 1) atTop (𝓝 0) := by
    have hc : Tendsto (fun a : ℝ => Complex.I * (a : ℂ)) atTop (comap Complex.im atTop) := by
      rw [tendsto_comap_iff]
      refine tendsto_id.congr fun a => ?_
      simp
    refine (isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto hc).trans_tendsto ?_
    have : Tendsto (fun a : ℝ => Real.exp (-Real.pi * a)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by
        have := Real.pi_pos; linarith))
    refine this.congr fun a => ?_
    simp
  have h2 : Tendsto (fun a : ℝ => (jacobiTheta (Complex.I * a)).re) atTop (𝓝 1) := by
    have h3 := (Complex.continuous_re.tendsto _).comp (h.add_const 1)
    simpa [Function.comp_def] using h3
  refine h2.congr fun a => ?_
  have : jacobiTheta (Complex.I * a) = (theta a : ℂ) := by
    unfold jacobiTheta theta
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination ((Real.pi : ℂ) * (n : ℂ) ^ 2 * (a : ℂ)) * Complex.I_sq
  rw [this, Complex.ofReal_re]

private lemma prod_tendsto :
    Tendsto (fun t : ℝ => ∏' n, (1 - eta_q n (Complex.I * t))) atTop (𝓝 1) := by
  have htprod : Tendsto (fun q : ℂ => ∏' (n : ℕ), (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    have := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := 𝓝 0) (g := 0)
      (f := fun (q : ℂ) (n : ℕ) => -q ^ (n + 1)) (bound := fun n => (1 / 2 : ℝ) ^ (n + 1))
    simp only [Pi.zero_apply, norm_neg, norm_pow, add_zero, tprod_one] at this
    simp_rw [sub_eq_add_neg]
    refine this
      (by simpa only [pow_succ'] using (summable_geometric_of_abs_lt_one (by norm_num)).mul_left _)
      (fun k => by simpa using ((continuous_pow (M := ℂ) (k + 1)).tendsto 0).neg) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq k
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq).le _
  have hq : Tendsto (fun t : ℝ => Function.Periodic.qParam 1 (Complex.I * t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by
        have := Real.pi_pos; linarith))
    refine this.congr fun t => ?_
    rw [Function.Periodic.norm_qParam]
    simp
  exact htprod.comp hq

private lemma eta_norm (t : ℝ) :
    ‖eta (Complex.I * t)‖ ^ 2 =
      Real.exp (-(2 * Real.pi * t * 1 / 12)) * ‖∏' n, (1 - eta_q n (Complex.I * t))‖ ^ 2 := by
  unfold eta
  rw [norm_mul, mul_pow, Function.Periodic.norm_qParam, ← Real.exp_nat_mul]
  congr 2
  simp
  ring

private lemma Z_long (R : ℝ) (hR : 0 < R) :
    Tendsto (fun t => Z R t * Real.exp (-(2 * Real.pi * t * 1 / 12))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => theta (2 * t / R ^ 2)) atTop (𝓝 1) := by
    refine theta_tendsto.comp ?_
    have : Tendsto (fun t : ℝ => (2 / R ^ 2) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    exact this.congr fun t => by ring
  have h2 : Tendsto (fun t : ℝ => theta (t * R ^ 2 / 2)) atTop (𝓝 1) := by
    refine theta_tendsto.comp ?_
    have : Tendsto (fun t : ℝ => (R ^ 2 / 2) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    exact this.congr fun t => by ring
  have h3 := (h1.mul h2).div (prod_tendsto.norm.pow 2) (by simp)
  have h4 : Tendsto (fun t : ℝ => theta (2 * t / R ^ 2) * theta (t * R ^ 2 / 2) /
      ‖∏' n, (1 - eta_q n (Complex.I * t))‖ ^ 2) atTop (𝓝 1) := by
    have e : (1 : ℝ) * 1 / ‖(1 : ℂ)‖ ^ 2 = 1 := by simp
    rw [e] at h3
    exact h3
  refine h4.congr fun t => ?_
  unfold Z
  rw [eta_norm, div_mul_eq_mul_div, mul_comm (Real.exp _), mul_div_mul_right _ _ (Real.exp_ne_zero _)]

theorem OMA.solution : type_of% @OMA.S_mo_344437.main := by
  refine ⟨?_, Z_S, ?_, Z_long, ?_⟩
  · intro R t hR ht
    have hR2 : 0 < R ^ 2 := by positivity
    have ha : 0 < 2 * t / R ^ 2 := by positivity
    have hb : 0 < t * R ^ 2 / 2 := by positivity
    have s1 := theta_summable ha
    have s2 := theta_summable hb
    unfold theta
    rw [s1.tsum_mul_tsum s2 (s1.mul_of_nonneg s2 (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le))]
    refine tsum_congr fun p => ?_
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  · intro R t hR
    unfold Z
    have e1 : 2 * t / (2 / R) ^ 2 = t * R ^ 2 / 2 := by field_simp; try ring
    have e2 : t * (2 / R) ^ 2 / 2 = 2 * t / R ^ 2 := by field_simp; try ring
    rw [e1, e2, mul_comm (theta (t * R ^ 2 / 2))]
  · intro R hR
    have h := (Z_long R hR).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [Function.comp_apply]
    rw [← one_div, Z_S R t hR ht']
    congr 2
    field_simp
