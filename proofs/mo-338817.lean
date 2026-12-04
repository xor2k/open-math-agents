import OMAStatements.S_mo_338817
open OMA.S_mo_338817
open MeasureTheory Set Filter

namespace OMAMoment338817

lemma weight_pos (a p y : ℝ) : 0 < weight a p y := by
  unfold weight
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)

lemma weight_le (a p y : ℝ) (hp : 0 ≤ p) :
    weight a p y ≤ Real.exp (-a*y^2) := by
  have h : (1+y^2)^(-p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg y]) (by linarith)
  unfold weight
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Real.exp_pos (-a*y^2)).le

lemma continuous_weight (a p : ℝ) : Continuous (weight a p) := by
  unfold weight
  have hbase : Continuous (fun y : ℝ => 1+y^2) := continuous_const.add (continuous_id.pow 2)
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul
    (hbase.rpow_const (fun y => Or.inl (show 1+y^2 ≠ 0 by positivity)))

lemma integrable_abs_moment (a p b : ℝ) (ha : 0 < a) (hp : 0 ≤ p) (r : ℕ) :
    Integrable (fun y : ℝ => |y|^r * weight a p y * Real.exp (|b*y|)) := by
  let c : ℝ := 1 + |b|
  have hg : Integrable (fun y : ℝ => Real.exp (-(a/2)*y^2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hc : Continuous (fun y : ℝ => |y|^r * weight a p y * Real.exp (|b*y|)) :=
    ((continuous_abs.pow r).mul (continuous_weight a p)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).abs)
  refine (hg.const_mul ((r.factorial : ℝ) * Real.exp (c^2/(2*a)))).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards with y
  have hw := weight_pos a p y
  have hpow : |y|^r ≤ (r.factorial : ℝ) * Real.exp |y| := by
    have h := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) r
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp h
  have hq : c * |y| - a/2 * y^2 ≤ c^2/(2*a) := by
    apply (le_div_iff₀ (show 0 < 2*a by positivity)).2
    rw [← sq_abs y]
    nlinarith only [sq_nonneg (a * |y| - c)]
  have he : |y| + -a*y^2 + |b*y| ≤ c^2/(2*a) + (-(a/2))*y^2 := by
    rw [abs_mul]
    dsimp [c] at hq
    linarith only [hq]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((r.factorial : ℝ) * Real.exp |y|) * Real.exp (-a*y^2) * Real.exp |b*y| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hpow (weight_le a p y hp) hw.le (by positivity)) (by positivity)
    _ = (r.factorial : ℝ) * Real.exp (|y| + -a*y^2 + |b*y|) := by
      simp only [Real.exp_add]
      ring
    _ ≤ (r.factorial : ℝ) * Real.exp (c^2/(2*a) + (-(a/2))*y^2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = _ := by rw [Real.exp_add, mul_assoc]

lemma integrable_moment (a p : ℝ) (ha : 0 < a) (hp : 0 ≤ p) (k : ℕ) :
    Integrable (fun y : ℝ => y^k * weight a p y) := by
  refine (integrable_abs_moment a p 0 ha hp k).mono'
    ((continuous_id.pow k).mul (continuous_weight a p)).aestronglyMeasurable ?_
  filter_upwards with y
  simp [Real.norm_eq_abs, abs_of_pos (weight_pos a p y)]

lemma coefficient_eq (a p : ℝ) (ha : 0 < a) (hp : 0 ≤ p) (k : ℕ) :
    coefficient a p k = ∫ y : ℝ, y^k * weight a p y := by
  let f : ℝ → ℝ := fun y => y^k * weight a p y
  have hf : Integrable f := integrable_moment a p ha hp k
  have hpre : (fun y : ℝ => -y) ⁻¹' Iic (0 : ℝ) = Ici 0 := by
    ext y
    simp
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (s := Iic 0) measurableSet_Iic
  rw [hpre] at hneg
  have href : (∫ y in Ici (0 : ℝ), f (-y)) = ∫ y in Iic (0 : ℝ), f y :=
    hneg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
  have hsym (y : ℝ) : f (-y) = (-1 : ℝ)^k * f y := by
    simp only [f, weight, neg_sq]
    rw [← neg_one_mul y, mul_pow]
    ring
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf
  rw [compl_Ioi, ← href, ← setIntegral_congr_set Ioi_ae_eq_Ici] at hsplit
  simp_rw [hsym] at hsplit
  rw [integral_const_mul] at hsplit
  change coefficient a p k = ∫ y, f y
  rw [← hsplit]
  unfold coefficient scaledU
  dsimp only
  rw [show 2*(((k : ℝ)+1)/2)-1 = (k : ℝ) by ring,
    show (((k : ℝ)+1)/2+1-p)-((k+1)/2)-1 = -p by ring]
  simp only [Real.rpow_natCast]
  change ((1+(-1 : ℝ)^k)/2) *
    (2 * ∫ y in Ioi (0 : ℝ), y^k * Real.exp (-a*y^2) * (1+y^2)^(-p)) = _
  have heq : (fun y : ℝ => y^k * Real.exp (-a*y^2) * (1+y^2)^(-p)) = f := by
    funext y
    exact mul_assoc _ _ _
  rw [heq]
  ring

lemma exp_hasSum (z : ℝ) :
    HasSum (fun n : ℕ => z^n / (n.factorial : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

lemma terms_hasSum (a p b : ℝ) (ha : 0 < a) (hp : 0 ≤ p) (r : ℕ) :
    HasSum (terms a p b r) (∫ y : ℝ, y^r * (weight a p y * Real.exp (b*y))) := by
  let F : ℕ → ℝ → ℝ := fun n y => (y^r * weight a p y) * ((b*y)^n / (n.factorial : ℝ))
  let B : ℕ → ℝ → ℝ := fun n y => (|y|^r * weight a p y) * (|b*y|^n / (n.factorial : ℝ))
  have hsB (y : ℝ) :
      HasSum (fun n => B n y) (|y|^r * weight a p y * Real.exp |b*y|) :=
    (exp_hasSum |b*y|).mul_left _
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hc : Continuous (F n) :=
      ((continuous_id.pow r).mul (continuous_weight a p)).mul
        (((continuous_const.mul continuous_id).pow n).div_const _)
    exact hc.aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ y ∂(volume : Measure ℝ), ‖F n y‖ ≤ B n y := by
    filter_upwards with y
    exact le_of_eq (by
      simp only [F, B, Real.norm_eq_abs, abs_mul, abs_pow, abs_div,
        abs_of_pos (weight_pos a p y), abs_of_nonneg (show 0 ≤ (n.factorial : ℝ) by positivity)])
  have hi : Integrable (fun y => ∑' n, B n y) := by
    simpa only [funext (fun y => (hsB y).tsum_eq)] using integrable_abs_moment a p b ha hp r
  have hsF (y : ℝ) :
      HasSum (fun n => F n y) (y^r * (weight a p y * Real.exp (b*y))) := by
    simpa only [F, mul_assoc] using (exp_hasSum (b*y)).mul_left (y^r * weight a p y)
  have hs := hasSum_integral_of_dominated_convergence B hm hb
    (Eventually.of_forall (fun y => (hsB y).summable)) hi (Eventually.of_forall hsF)
  have ht (n : ℕ) : (∫ y, F n y) = terms a p b r n := by
    calc
      _ = ∫ y : ℝ, (b^n / (n.factorial : ℝ)) * (y^(r+n) * weight a p y) := by
        apply integral_congr_ae
        filter_upwards with y
        dsimp [F]
        rw [mul_pow, pow_add]
        ring
      _ = _ := by rw [integral_const_mul, ← coefficient_eq a p ha hp]; rfl
  simpa only [ht] using hs

lemma integral_tilt_pos (a p b : ℝ) (ha : 0 < a) (hp : 0 ≤ p) :
    0 < ∫ y : ℝ, weight a p y * Real.exp (b*y) := by
  let f : ℝ → ℝ := fun y => weight a p y * Real.exp (b*y)
  have hpos (y : ℝ) : 0 < f y := mul_pos (weight_pos a p y) (Real.exp_pos _)
  have hc : Continuous f :=
    (continuous_weight a p).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hi : Integrable f := by
    refine (integrable_abs_moment a p b ha hp 0).mono' hc.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_pos (hpos y), pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self _)) (weight_pos a p y).le
  change 0 < ∫ y, f y
  rw [integral_pos_iff_support_of_nonneg (fun y => (hpos y).le) hi,
    Function.support_eq_univ (fun y => (hpos y).ne')]
  simp

end OMAMoment338817

theorem OMA.solution : type_of% @OMA.S_mo_338817.main := by
  intro x m τ σ ν hτ hσ hν
  dsimp only
  let s := Real.sqrt ν * σ
  let a := s^2 / (2*τ^2)
  let p := (ν+1)/2
  let b := s*(m-x)/τ^2
  change
    0 < (∫ y : ℝ, weight a p y * Real.exp (b*y)) ∧
    Summable (terms a p b 0) ∧ Summable (terms a p b 1) ∧
    x + s * ((∫ y : ℝ, y * (weight a p y * Real.exp (b*y))) /
      ∫ y : ℝ, weight a p y * Real.exp (b*y)) =
    x + s * ((∑' n, terms a p b 1 n) / ∑' n, terms a p b 0 n)
  have hs : 0 < s := mul_pos (Real.sqrt_pos.2 hν) hσ
  have ha : 0 < a := by dsimp [a]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have h0 := OMAMoment338817.terms_hasSum a p b ha hp 0
  have h1 := OMAMoment338817.terms_hasSum a p b ha hp 1
  refine ⟨OMAMoment338817.integral_tilt_pos a p b ha hp, h0.summable, h1.summable, ?_⟩
  rw [h0.tsum_eq, h1.tsum_eq]
  simp
