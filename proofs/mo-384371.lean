import OMAStatements.S_mo_384371

namespace OMA.S_mo_384371.Proof
open Real Set MeasureTheory InformationTheory

private lemma polar_deriv (r : ℝ) (hr : 0 ≤ r) :
    side (cosh r - 1) = sinh r ∧ HasDerivAt (fun x => cosh x - 1) (sinh r) r := by
  refine ⟨?_, (hasDerivAt_cosh r).sub_const 1⟩
  have h : 1 + (cosh r - 1) = cosh r := by ring
  unfold side
  rw [h, show cosh r ^ 2 - 1 = sinh r ^ 2 by linarith [cosh_sq_sub_sinh_sq r],
    sqrt_sq (sinh_nonneg_iff.mpr hr)]

private lemma polar_bij : BijOn (fun r : ℝ => cosh r - 1) (Ioi 0) (Ioi 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hr' : 0 < r := hr
    have h : cosh 0 < cosh r := cosh_strictMonoOn
      (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hr'.le) hr'
    rw [cosh_zero] at h
    exact sub_pos.mpr h
  · intro x hx y hy hxy
    change cosh x - 1 = cosh y - 1 at hxy
    exact cosh_strictMonoOn.injOn (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hx)))
      (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hy))) (by linarith)
  · intro t ht
    have h : 1 < 1 + t := by linarith [mem_Ioi.mp ht]
    refine ⟨arcosh (1 + t), arcosh_pos h, ?_⟩
    change cosh (arcosh (1 + t)) - 1 = t
    rw [cosh_arcosh h.le]
    ring

private lemma polar_integral (g : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), g t) =
      ∫ r in Ioi (0 : ℝ), sinh r * g (cosh r - 1) := by
  calc
    (∫ t in Ioi (0 : ℝ), g t) =
        ∫ t in (fun r : ℝ => cosh r - 1) '' Ioi 0, g t := by rw [polar_bij.image_eq]
    _ = ∫ r in Ioi (0 : ℝ), |sinh r| • g (cosh r - 1) :=
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun r hr => (polar_deriv r (le_of_lt (mem_Ioi.mp hr))).2.hasDerivWithinAt)
        polar_bij.injOn g
    _ = _ := setIntegral_congr_fun measurableSet_Ioi fun r hr => by
      rw [smul_eq_mul, abs_of_pos (sinh_pos_iff.mpr (mem_Ioi.mp hr))]

private lemma polar_loss (r u : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) (θ a : ℝ) :
    loss (cosh u - 1) a (cosh r - 1, θ) =
      cosh u * cosh r - sinh u * sinh r * cos (θ - a) - 1 := by
  simp only [loss, (polar_deriv u hu).1, (polar_deriv r hr).1]
  ring

private lemma origin_loss (a : ℝ) (z : Polar) : loss 0 a z = z.1 := by
  simp [loss, side]

private lemma exp_mass {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun t => exp (-(1 / v) * t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), exp (-(1 / v) * t)) = v := by
  have h : -(1 / v) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hv)
  refine ⟨integrableOn_exp_mul_Ioi h 0, ?_⟩
  rw [integral_exp_mul_Ioi h 0]
  simp

private lemma exp_moment {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun t => t * exp (-(1 / v) * t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), t * exp (-(1 / v) * t)) = v ^ 2 := by
  have hp : 0 < 1 / v := one_div_pos.mpr hv
  have htwo : (2 : ℝ) - 1 = 1 := by norm_num
  constructor
  · have h : IntegrableOn (fun x : ℝ => exp (-x) * x) (Ioi 0) := by
      simpa only [htwo, Real.rpow_one] using
        (Real.GammaIntegral_convergent (s := 2) (by norm_num))
    have h' := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => exp (-x) * x) 0 hp).2 (by simpa only [mul_zero] using h)
    refine (h'.const_mul v).congr (ae_of_all _ fun t => ?_)
    change v * (exp (-(1 / v * t)) * (1 / v * t)) = t * exp (-(1 / v) * t)
    rw [neg_mul]
    field_simp [hv.ne']
  · have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1 / v) (by norm_num) hp
    have hG : Gamma (2 : ℝ) = 1 := by
      convert Gamma_nat_eq_factorial 1 using 1 <;> norm_num
    simpa [htwo, hG, ← neg_mul] using h

private lemma exp_side {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun t => side t * exp (-(1 / v) * t)) (Ioi 0) := by
  have hdom : IntegrableOn (fun t => (1 + t) * exp (-(1 / v) * t)) (Ioi 0) := by
    refine ((exp_mass hv).1.add (exp_moment hv).1).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.add_apply, add_mul, one_mul]
  refine hdom.mono' (by unfold side; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := le_of_lt (mem_Ioi.mp ht)
  have hs : side t ≤ 1 + t := by
    unfold side
    calc
      √((1 + t) ^ 2 - 1) ≤ √((1 + t) ^ 2) := sqrt_le_sqrt (by linarith)
      _ = 1 + t := sqrt_sq (by positivity)
  have hs₀ : 0 ≤ side t := sqrt_nonneg _
  rw [norm_mul, Real.norm_of_nonneg hs₀, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right hs (exp_pos _).le

private lemma angle_one :
    IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 (2 * π)) ∧
      (∫ _ in Ioc (0 : ℝ) (2 * π), (1 : ℝ)) = 2 * π := by
  exact ⟨integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top),
    by simp [pi_pos.le]⟩

private lemma angle_cos (a : ℝ) :
    IntegrableOn (fun θ => cos (θ - a)) (Ioc 0 (2 * π)) ∧
      (∫ θ in Ioc (0 : ℝ) (2 * π), cos (θ - a)) = 0 := by
  refine ⟨(by fun_prop : Continuous (fun θ => cos (θ - a))).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self, ?_⟩
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
    intervalIntegral.integral_comp_sub_right cos a, integral_cos,
    show 2 * π - a = (0 - a) + 2 * π by ring, sin_add_two_pi, sub_self]

private lemma radial {v : ℝ} {w : ℝ → ℝ} (hv : 0 < v)
    (hw : IntegrableOn (fun t => w t * exp (-(1 / v) * t)) (Ioi 0)) :
    Integrable (fun z => w z.1 * gibbs v z) area ∧
      (∫ z, w z.1 * gibbs v z ∂area) =
        (∫ t in Ioi (0 : ℝ), w t * exp (-(1 / v) * t)) / v := by
  let k : ℝ := 1 / (2 * π * v)
  have heq : (fun z : Polar => w z.1 * gibbs v z) =
      fun z => (k * (w z.1 * exp (-(1 / v) * z.1))) * (1 : ℝ) := by
    funext z
    simp only [gibbs, k, mul_one]
    ring
  rw [heq]
  refine ⟨(hw.const_mul k).mul_prod angle_one.1, ?_⟩
  rw [area, integral_prod_mul (fun t => k * (w t * exp (-(1 / v) * t)))
    (fun _ : ℝ => (1 : ℝ)), angle_one.2, integral_const_mul]
  dsimp [k]
  field_simp [hv.ne', pi_ne_zero]

private lemma gibbs_mass {v : ℝ} (hv : 0 < v) :
    Integrable (gibbs v) area ∧ (∫ z, gibbs v z ∂area) = 1 := by
  have h := radial (w := fun _ => 1) hv (by simpa using (exp_mass hv).1)
  simp only [one_mul] at h
  rwa [(exp_mass hv).2, div_self hv.ne'] at h

private lemma gibbs_moment {v : ℝ} (hv : 0 < v) :
    Integrable (fun z => z.1 * gibbs v z) area ∧
      (∫ z, z.1 * gibbs v z ∂area) = v := by
  have h := radial (w := fun t => t) hv (exp_moment hv).1
  rwa [(exp_moment hv).2, sq, mul_div_cancel_right₀ _ hv.ne'] at h

private lemma gibbs_loss {v : ℝ} (hv : 0 < v) (s a : ℝ) :
    Integrable (fun z => loss s a z * gibbs v z) area ∧
      (∫ z, loss s a z * gibbs v z ∂area) = v + s * (1 + v) := by
  let c : ℝ := side s * (1 / (2 * π * v))
  let p : Polar → ℝ := fun z => s * gibbs v z + (1 + s) * (z.1 * gibbs v z)
  let q : Polar → ℝ := fun z =>
    (c * (side z.1 * exp (-(1 / v) * z.1))) * cos (z.2 - a)
  have hp₁ := (gibbs_mass hv).1.const_mul s
  have hp₂ := (gibbs_moment hv).1.const_mul (1 + s)
  have hp : Integrable p area := hp₁.add hp₂
  have hq : Integrable q area := ((exp_side hv).const_mul c).mul_prod (angle_cos a).1
  have hq_int : (∫ z, q z ∂area) = 0 := by
    dsimp only [q]
    rw [area, integral_prod_mul (fun t => c * (side t * exp (-(1 / v) * t)))
      (fun θ => cos (θ - a)), (angle_cos a).2, mul_zero]
  have hp_int : (∫ z, p z ∂area) = v + s * (1 + v) := by
    dsimp [p]
    rw [integral_add hp₁ hp₂, integral_const_mul, integral_const_mul,
      (gibbs_mass hv).2, (gibbs_moment hv).2]
    ring
  have heq : (fun z => loss s a z * gibbs v z) = fun z => p z - q z := by
    funext z
    simp only [p, q, c, loss, gibbs]
    ring
  rw [heq]
  exact ⟨hp.sub hq, by rw [integral_sub hp hq, hp_int, hq_int, sub_zero]⟩

private lemma gibbs_pos {v : ℝ} (hv : 0 < v) (z : Polar) : 0 < gibbs v z := by
  unfold gibbs
  positivity

private lemma gibbs_log {v : ℝ} (hv : 0 < v) (z : Polar) :
    log (gibbs v z) = -log (2 * π * v) - (1 / v) * z.1 := by
  rw [gibbs, log_mul (by positivity) (exp_pos _).ne', log_exp, one_div, log_inv, neg_mul,
    sub_eq_add_neg, one_div]

private lemma cross_entropy {v : ℝ} (hv : 0 < v) {f : Polar → ℝ}
    (hf : Integrable f area) (hm : Integrable (fun z => z.1 * f z) area)
    (hf_val : (∫ z, f z ∂area) = 1) (hm_val : (∫ z, z.1 * f z ∂area) = v) :
    Integrable (fun z => -(f z * log (gibbs v z))) area ∧
      (∫ z, -(f z * log (gibbs v z)) ∂area) = 1 + log (2 * π * v) := by
  have heq : (fun z => -(f z * log (gibbs v z))) = fun z =>
      log (2 * π * v) * f z + (1 / v) * (z.1 * f z) := by
    funext z
    rw [gibbs_log hv]
    ring
  have h₁ := hf.const_mul (log (2 * π * v))
  have h₂ := hm.const_mul (1 / v)
  rw [heq]
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, hf_val, hm_val,
    mul_one, one_div_mul_cancel hv.ne', add_comm]

private lemma kl_gap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (-(p * log q) + q - p) - (-(p * log p)) = q * klFun (p / q) := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · simp [klFun]
  · rw [klFun, log_div hp'.ne' hq.ne']
    field_simp [hq.ne']
    ring

private lemma max_entropy {v : ℝ} (hv : 0 < v) (f : Polar → ℝ) (hf : admissible v f) :
    Integrable (fun z => max (info f z) 0) area ∧
      (Integrable (info f) area →
        (∫ z, info f z ∂area) ≤ 1 + log (2 * π * v) ∧
        ((∫ z, info f z ∂area) = 1 + log (2 * π * v) ↔ f =ᵐ[area] gibbs v)) := by
  rcases hf with ⟨hf_nn, hf_int, hf_mass, hf_mom, hf_mom_val, _⟩
  let H : Polar → ℝ := fun z => -(f z * log (gibbs v z)) + gibbs v z - f z
  have hc := cross_entropy hv hf_int hf_mom hf_mass hf_mom_val
  have hH : Integrable H area := (hc.1.add (gibbs_mass hv).1).sub hf_int
  have hH_val : (∫ z, H z ∂area) = 1 + log (2 * π * v) := by
    calc
      (∫ z, H z ∂area) =
          (∫ z, -(f z * log (gibbs v z)) + gibbs v z ∂area) - (∫ z, f z ∂area) :=
        integral_sub (hc.1.add (gibbs_mass hv).1) hf_int
      _ = 1 + log (2 * π * v) := by
        rw [integral_add hc.1 (gibbs_mass hv).1, hc.2, (gibbs_mass hv).2, hf_mass,
          add_sub_cancel_right]
  have hdiff : 0 ≤ᵐ[area] (fun z => H z - info f z) := by
    filter_upwards [hf_nn] with z hz
    change 0 ≤ (-(f z * log (gibbs v z)) + gibbs v z - f z) - (-(f z * log (f z)))
    rw [kl_gap hz (gibbs_pos hv z)]
    exact mul_nonneg (gibbs_pos hv z).le (klFun_nonneg (div_nonneg hz (gibbs_pos hv z).le))
  constructor
  · have hm : Measurable (fun x : ℝ => max (-(x * log x)) 0) :=
      ((measurable_id.mul measurable_log).neg).max measurable_const
    refine hH.norm.mono' (hm.comp_aemeasurable hf_int.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hdiff] with z hz
    have hz' : info f z ≤ H z := sub_nonneg.mp hz
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (hz'.trans (le_abs_self _)) (abs_nonneg _)
  · intro hi
    have hd := hH.sub hi
    have hval : (∫ z, H z - info f z ∂area) =
        1 + log (2 * π * v) - ∫ z, info f z ∂area := by
      rw [integral_sub hH hi, hH_val]
    refine ⟨sub_nonneg.mp (hval ▸ integral_nonneg_of_ae hdiff), ?_⟩
    have heq : ((∫ z, info f z ∂area) = 1 + log (2 * π * v)) ↔
        (∫ z, H z - info f z ∂area) = 0 := by
      rw [hval, sub_eq_zero, eq_comm]
    rw [heq, integral_eq_zero_iff_of_nonneg_ae hdiff hd]
    constructor
    · intro he
      filter_upwards [he, hf_nn] with z hz hn
      have hq := gibbs_pos hv z
      change (-(f z * log (gibbs v z)) + gibbs v z - f z) - (-(f z * log (f z))) = 0 at hz
      rwa [kl_gap hn hq, mul_eq_zero_iff_left hq.ne',
        klFun_eq_zero_iff (div_nonneg hn hq.le), div_eq_one_iff_eq hq.ne'] at hz
    · intro he
      filter_upwards [he, hf_nn] with z hz hn
      have hq := gibbs_pos hv z
      change (-(f z * log (gibbs v z)) + gibbs v z - f z) - (-(f z * log (f z))) = 0
      rw [kl_gap hn hq, hz, div_self hq.ne', klFun_one, mul_zero]

end OMA.S_mo_384371.Proof

open MeasureTheory OMA.S_mo_384371 OMA.S_mo_384371.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_384371.main := by
  refine ⟨polar_deriv, polar_bij, polar_integral, polar_loss, origin_loss, ?_⟩
  intro v hv
  have hmass := gibbs_mass hv
  have hmom := gibbs_moment hv
  have hstrict : ∀ s : ℝ, 0 < s → ∀ a : ℝ, v < ∫ z, loss s a z * gibbs v z ∂area := by
    intro s hs a
    rw [(gibbs_loss hv s a).2]
    exact lt_add_of_pos_right _ (mul_pos hs (by linarith))
  have hinfo := cross_entropy hv hmass.1 hmom.1 hmass.2 hmom.2
  exact ⟨⟨ae_of_all _ fun z => (gibbs_pos hv z).le, hmass.1, hmass.2, hmom.1, hmom.2,
    fun s hs a => ⟨(gibbs_loss hv s a).1, (hstrict s hs a).le⟩⟩,
    hstrict, hinfo.1, hinfo.2, max_entropy hv⟩
