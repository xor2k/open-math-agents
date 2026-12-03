import OMAStatements.S_mo_470760
import Mathlib

namespace H470760
open MeasureTheory ProbabilityTheory OMA.S_mo_470760

theorem heat_cos (t x : ℝ) (ht : 0 ≤ t) : heat Real.cos t x = Real.exp (-t) * Real.cos x := by
  unfold heat
  have hint : Integrable (fun y : ℝ => Complex.exp (↑(x + y) * Complex.I)) (gaussianReal 0 (2 * t.toNNReal)) := by
    apply Integrable.of_bound (C := 1)
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · exact Filter.Eventually.of_forall (fun y => by rw [Complex.norm_exp_ofReal_mul_I])
  have h1 : (fun y => Real.cos (x + y)) = fun y => (Complex.exp (↑(x + y) * Complex.I)).re := by
    ext y; rw [Complex.exp_ofReal_mul_I_re]
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [h1, hre]
  have h2 : ∫ y, Complex.exp (↑(x + y) * Complex.I) ∂(gaussianReal 0 (2 * t.toNNReal)) =
      Complex.exp (↑x * Complex.I) * charFun (gaussianReal 0 (2 * t.toNNReal)) 1 := by
    rw [charFun_apply_real, ← integral_const_mul]
    congr 1; ext y; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h2, charFun_gaussianReal]
  have h3 : (↑(1:ℝ) * ↑(0:ℝ) * Complex.I - ↑↑(2 * t.toNNReal) * ↑(1:ℝ) ^ 2 / 2 : ℂ) = ((-t : ℝ) : ℂ) := by
    push_cast; rw [Real.coe_toNNReal _ ht]; ring
  rw [h3, ← Complex.ofReal_exp, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem heat_acos (a t x : ℝ) (ht : 0 ≤ t) :
    heat (fun x => a * Real.cos x) t x = a * (Real.exp (-t) * Real.cos x) := by
  have := heat_cos t x ht
  unfold heat at this ⊢
  rw [integral_const_mul, this]

theorem tk_le (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) :
    t ^ k * Real.exp (-t) ≤ Real.exp (-1) := by
  have htk : t ^ k ≤ t := by
    calc t ^ k ≤ t ^ 1 := pow_le_pow_of_le_one h0.le h1 hk
      _ = t := pow_one t
  have hexp : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  have : t * Real.exp (-t) ≤ Real.exp (-1) := by
    calc t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  calc t ^ k * Real.exp (-t) ≤ t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right htk (Real.exp_pos _).le
    _ ≤ _ := this

theorem greatest_acos (k : ℕ) (hk : 1 ≤ k) (a : ℝ) :
    IsGreatest (heatValues k (fun x => a * Real.cos x)) (|a| * Real.exp (-1)) := by
  constructor
  · refine ⟨1, 0, one_pos, le_rfl, ?_⟩
    rw [heat_acos a 1 0 zero_le_one]
    simp [abs_mul, abs_of_pos (Real.exp_pos _)]
  · rintro b ⟨t, x, h0, h1, rfl⟩
    rw [heat_acos a t x h0.le, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hc : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    have := tk_le k hk t h0 h1
    have hta : 0 ≤ t ^ k := by positivity
    calc t ^ k * (|a| * (Real.exp (-t) * |Real.cos x|))
        = |a| * |Real.cos x| * (t ^ k * Real.exp (-t)) := by ring
      _ ≤ |a| * 1 * Real.exp (-1) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hc (abs_nonneg a)) this
            (by positivity) (by positivity)
      _ = _ := by ring

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def rho : ℝ → ℝ := bump.normed volume

noncomputable def m (δ : ℝ) : ℝ := ∫ z, rho z * Real.cos (δ * z)

theorem rho_moll : IsMollifier rho := by
  refine ⟨bump.contDiff_normed, bump.hasCompactSupport_normed, fun z => bump.nonneg_normed z,
    fun z => bump.normed_neg z, ?_, bump.integral_normed⟩
  rw [rho, bump.support_normed_eq]
  intro z hz
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
  have : bump.rOut = 1 := rfl
  rw [this] at hz
  exact ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩

theorem rho_nonneg (z : ℝ) : 0 ≤ rho z := bump.nonneg_normed z
theorem rho_integrable : Integrable rho := bump.integrable_normed
theorem rho_integral : ∫ z, rho z = 1 := bump.integral_normed
theorem rho_cont : Continuous rho := (bump.contDiff_normed (n := 0)).continuous

theorem mollify_cos (δ x : ℝ) : mollify rho Real.cos δ x = m δ * Real.cos x := by
  unfold mollify m
  have hi1 : Integrable (fun z => rho z * Real.cos (δ * z)) := by
    apply Continuous.integrable_of_hasCompactSupport (by have := rho_cont; fun_prop)
    exact bump.hasCompactSupport_normed.mul_right
  have hi2 : Integrable (fun z => rho z * Real.sin (δ * z)) := by
    apply Continuous.integrable_of_hasCompactSupport (by have := rho_cont; fun_prop)
    exact bump.hasCompactSupport_normed.mul_right
  have hodd : ∫ z, rho z * Real.sin (δ * z) = 0 := by
    have h := integral_neg_eq_self (fun z => rho z * Real.sin (δ * z)) volume
    have hneg : (fun z => rho (-z) * Real.sin (δ * -z)) = fun z => -(rho z * Real.sin (δ * z)) := by
      ext z; rw [rho, bump.normed_neg]; rw [mul_neg, Real.sin_neg]; ring
    rw [hneg, integral_neg] at h
    linarith
  have hsplit : (fun z => rho z * Real.cos (x - δ * z)) =
      fun z => Real.cos x * (rho z * Real.cos (δ * z)) + Real.sin x * (rho z * Real.sin (δ * z)) := by
    ext z; rw [Real.cos_sub]; ring
  rw [hsplit, integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
    integral_const_mul, hodd]
  ring

theorem gap : ∀ C η : ℝ, 0 < C → 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < η ∧ C * δ ^ 4 < 1 - m δ := by
  intro C η hC hη
  set I := ∫ z, rho z * z ^ 2 with hI
  have hIpos : 0 < I := by
    have hint : Integrable (fun z => rho z * z ^ 2) := by
      apply Continuous.integrable_of_hasCompactSupport (by have := rho_cont; fun_prop)
      exact bump.hasCompactSupport_normed.mul_right
    rw [hI, integral_pos_iff_support_of_nonneg (fun z => mul_nonneg (rho_nonneg z) (sq_nonneg z)) hint]
    have hsub : Set.Ioo (1/2 : ℝ) 1 ⊆ Function.support (fun z => rho z * z ^ 2) := by
      intro z hz
      have hz1 : z ∈ Function.support rho := by
        rw [rho, bump.support_normed_eq]
        simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
        have : bump.rOut = 1 := rfl
        rw [this, abs_of_pos (by linarith [hz.1])]; exact hz.2
      simp only [Function.mem_support] at hz1 ⊢
      exact mul_ne_zero hz1 (by nlinarith [hz.1])
    exact lt_of_lt_of_le (by simp; norm_num) (measure_mono hsub)
  have hm : ∀ δ, 0 < δ → δ ≤ 1 → (43/96) * δ ^ 2 * I ≤ 1 - m δ := by
    intro δ h0 h1
    have hi1 : Integrable (fun z => rho z * Real.cos (δ * z)) := by
      apply Continuous.integrable_of_hasCompactSupport (by have := rho_cont; fun_prop)
      exact bump.hasCompactSupport_normed.mul_right
    have hint : Integrable (fun z => rho z * z ^ 2) := by
      apply Continuous.integrable_of_hasCompactSupport (by have := rho_cont; fun_prop)
      exact bump.hasCompactSupport_normed.mul_right
    have h1m : 1 - m δ = ∫ z, (rho z - rho z * Real.cos (δ * z)) := by
      rw [integral_sub rho_integrable hi1, rho_integral]
      rfl
    rw [h1m, hI, ← integral_const_mul]
    apply integral_mono (hint.const_mul _) (rho_integrable.sub hi1)
    intro z
    by_cases hz : |z| < 1
    · have hs : |δ * z| ≤ 1 := by
        rw [abs_mul, abs_of_pos h0]
        calc δ * |z| ≤ 1 * 1 := mul_le_mul h1 hz.le (abs_nonneg z) zero_le_one
          _ = 1 := by ring
      have hb := Real.cos_bound hs
      have hb2 := (abs_le.1 hb).2
      have hz4 : |δ * z| ^ 4 ≤ (δ * z) ^ 2 := by
        rw [show |δ * z| ^ 4 = (|δ * z| ^ 2) ^ 2 by ring, sq_abs]
        have : (δ * z) ^ 2 ≤ 1 := by nlinarith [sq_abs (δ * z), abs_nonneg (δ * z)]
        nlinarith [sq_nonneg (δ * z)]
      have hr := rho_nonneg z
      show 43 / 96 * δ ^ 2 * (rho z * z ^ 2) ≤ rho z - rho z * Real.cos (δ * z)
      have : 43 / 96 * (δ * z) ^ 2 ≤ 1 - Real.cos (δ * z) := by nlinarith
      have hr' : 0 ≤ rho z := hr
      nlinarith [mul_le_mul_of_nonneg_left this hr']
    · have h0z : rho z = 0 := by
        rw [← Function.notMem_support, rho, bump.support_normed_eq]
        simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact hz
      show 43 / 96 * δ ^ 2 * (rho z * z ^ 2) ≤ rho z - rho z * Real.cos (δ * z)
      rw [h0z]; simp
  set a := min (min (η / 2) 1) (Real.sqrt (43 * I / (96 * C)) / 2) with ha
  have hsq : 0 < Real.sqrt (43 * I / (96 * C)) := Real.sqrt_pos.2 (by positivity)
  have ha0 : 0 < a := lt_min (lt_min (by linarith) one_pos) (by linarith)
  have ha1 : a ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have haη : a < η := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have has : a ≤ Real.sqrt (43 * I / (96 * C)) / 2 := min_le_right _ _
  refine ⟨a, ha0, haη, lt_of_lt_of_le ?_ (hm a ha0 ha1)⟩
  have hsq2 : Real.sqrt (43 * I / (96 * C)) ^ 2 = 43 * I / (96 * C) := Real.sq_sqrt (by positivity)
  have ha2 : a ^ 2 < 43 * I / (96 * C) := by nlinarith
  have : C * a ^ 2 < 43 / 96 * I := by
    rw [lt_div_iff₀ (by positivity)] at ha2; nlinarith
  have hpa : 0 < a ^ 2 := by positivity
  nlinarith

end H470760

open H470760 in
theorem OMA.solution : type_of% @OMA.S_mo_470760.main := by
  have hdiff : ∀ δ, (fun x => Real.cos x - OMA.S_mo_470760.mollify rho Real.cos δ x) =
      fun x => (1 - m δ) * Real.cos x := by
    intro δ; ext x; rw [mollify_cos]; ring
  have hu : (fun x => Real.cos x) = fun x => (1 : ℝ) * Real.cos x := by ext x; ring
  refine ⟨rho, Real.cos, rho_moll, Real.contDiff_cos, Real.abs_cos_le_one, ?_, ?_, ?_⟩
  · have := (greatest_acos 1 le_rfl 1).bddAbove
    rw [← hu] at this; exact this
  · intro δ _
    rw [hdiff δ]; exact (greatest_acos 3 (by norm_num) _).bddAbove
  · intro C η hC hη
    obtain ⟨δ, h0, h1, h2⟩ := gap C η hC hη
    refine ⟨δ, h0, h1, ?_⟩
    unfold OMA.S_mo_470760.heatNorm
    rw [hdiff δ, (greatest_acos 3 (by norm_num) _).csSup_eq]
    have h1' := (greatest_acos 1 le_rfl 1).csSup_eq
    rw [← hu] at h1'
    rw [h1', abs_one, one_mul]
    have := Real.exp_pos (-1)
    have : C * δ ^ 4 < |1 - m δ| := lt_of_lt_of_le h2 (le_abs_self _)
    nlinarith
