import OMAStatements.S_mo_457951
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.Helper
open OMA.S_mo_457951

lemma timeMeasure_finite (T : ℝ) : IsFiniteMeasure (timeMeasure T) := by
  constructor
  unfold timeMeasure
  rw [Measure.comap_apply _ Subtype.val_injective
    (fun s hs => MeasurableSet.subtype_image measurableSet_Icc hs) _ MeasurableSet.univ]
  rw [Set.image_univ, Subtype.range_coe]
  simp

lemma rot_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) (θ : ℝ) :
    ‖-Real.sin θ • x + Real.cos θ • y‖ ≤ ‖x‖ + ‖y‖ := by
  calc _ ≤ ‖-Real.sin θ • x‖ + ‖Real.cos θ • y‖ := norm_add_le _ _
    _ ≤ ‖x‖ + ‖y‖ := by
      rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ))
        (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ))

end OMA.Helper

open OMA.S_mo_457951 in
theorem OMA.solution : type_of% @OMA.S_mo_457951.main := by
  intro T hT
  let _ : MeasurableSpace (Path T) := borel (Path T)
  have _ : BorelSpace (Path T) := ⟨rfl⟩
  intro μ hμ hcent g density hg hdc ⟨B, hB⟩ hfd t
  have := OMA.Helper.timeMeasure_finite T
  set τ := timeMeasure T with hτ
  set M := τ.real Set.univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 ⟨0, le_refl 0, hT.le⟩)
  have hBM : 0 ≤ B * M := mul_nonneg hB0 hM0
  set D := fderiv ℝ g with hDdef
  have hDc : Continuous D := hg.continuous_fderiv (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hev : ∀ s : Time T, Continuous (fun y : Path T => y s) := fun s => continuous_eval_const s
  have hDn : ∀ a, ‖D a‖ ≤ B * M := by
    intro a
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB0 hM0) fun h => ?_
    rw [hfd]
    calc ‖∫ s, density a s * h s ∂τ‖ ≤ (B * ‖h‖) * M := by
          apply norm_integral_le_of_norm_le_const
          refine Filter.Eventually.of_forall fun s => ?_
          rw [norm_mul]
          exact mul_le_mul (by rw [Real.norm_eq_abs]; exact hB a s) (h.norm_coe_le_norm s)
            (norm_nonneg _) hB0
      _ = B * M * ‖h‖ := by ring
  have hDb : ∀ a b : Path T, ∀ c : ℝ, ‖D a b * c‖ ≤ B * M * (‖b‖ * ‖c‖) := by
    intro a b c
    rw [norm_mul, ← mul_assoc]
    gcongr
    exact (D a).le_of_opNorm_le (hDn a) b
  have hgrow : ∀ y, |g y| ≤ |g 0| + B * M * ‖y‖ := by
    intro y
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := g) (s := Set.univ) (x := 0) (y := y)
      (fun x _ => hgd x) (fun x _ => hDn x) convex_univ trivial trivial
    rw [sub_zero, Real.norm_eq_abs] at this
    have h2 := abs_sub_abs_le_abs_sub (g y) (g 0)
    linarith
  have hn2 : Integrable (fun y : Path T => ‖y‖ ^ 2) μ := by
    have := (IsGaussian.memLp_id μ ((2:ℕ):ENNReal) (by simp)).integrable_norm_pow (p := 2) (by norm_num)
    simpa using this
  have hid_int : Integrable (fun x : Path T => x) μ :=
    (IsGaussian.memLp_id μ 1 (by simp)).integrable le_rfl
  have hn1 : Integrable (fun y : Path T => ‖y‖) μ := hid_int.norm
  have ht_int : Integrable (fun y : Path T => y t) μ :=
    hn1.mono' (hev t).aestronglyMeasurable
      (ae_of_all _ fun y => y.norm_coe_le_norm t)
  have hg_int : Integrable g μ :=
    ((integrable_const |g 0|).add (hn1.const_mul (B*M))).mono' hg.continuous.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hgrow y)
  have htg_int : Integrable (fun y : Path T => y t * g y) μ := by
    refine ((hn1.const_mul |g 0|).add (hn2.const_mul (B*M))).mono'
      ((hev t).mul hg.continuous).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have h1 := y.norm_coe_le_norm t
    have h2 := hgrow y
    rw [norm_mul, Real.norm_eq_abs (g y)]
    show _ ≤ |g 0| * ‖y‖ + B * M * ‖y‖ ^ 2
    calc ‖y t‖ * |g y| ≤ ‖y‖ * (|g 0| + B * M * ‖y‖) :=
          mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have hcent0 : ∫ x, x ∂μ = 0 := by
    ext s
    have := (ContinuousMap.evalCLM ℝ s : Path T →L[ℝ] ℝ).integral_comp_comm hid_int
    simp only [ContinuousMap.evalCLM_apply] at this
    rw [ContinuousMap.zero_apply, ← this]
    exact hcent s
  have hDzero : ∀ a, ∫ b, D a b ∂μ = 0 := by
    intro a
    rw [(D a).integral_comp_comm hid_int, hcent0, map_zero]
  have hrot := IsGaussian.map_rotation_eq_self (μ := μ) (by simpa using hcent0)
  have hFTC : ∀ x y : Path T, g y - g x = ∫ θ in (0:ℝ)..(Real.pi/2),
      D (Real.cos θ • x + Real.sin θ • y) (-Real.sin θ • x + Real.cos θ • y) := by
    intro x y
    have hderiv : ∀ θ, HasDerivAt (fun θ => g (Real.cos θ • x + Real.sin θ • y))
        (D (Real.cos θ • x + Real.sin θ • y) (-Real.sin θ • x + Real.cos θ • y)) θ := by
      intro θ
      have h1 : HasDerivAt (fun θ : ℝ => Real.cos θ • x + Real.sin θ • y)
          (-Real.sin θ • x + Real.cos θ • y) θ :=
        ((Real.hasDerivAt_cos θ).smul_const x).add ((Real.hasDerivAt_sin θ).smul_const y)
      exact (hgd _).hasFDerivAt.comp_hasDerivAt θ h1
    have hcont : Continuous (fun θ : ℝ =>
        D (Real.cos θ • x + Real.sin θ • y) (-Real.sin θ • x + Real.cos θ • y)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
      (hcont.intervalIntegrable _ _)]
    simp
  set ν := μ.prod μ with hν
  have hL : ∫ x, x t * g x ∂μ = ∫ p, (g p.2 - g p.1) * p.2 t ∂ν := by
    have e1 : ∫ p, (g p.2 - g p.1) * p.2 t ∂ν =
        ∫ p, (1:ℝ) * (p.2 t * g p.2) ∂ν - ∫ p, g p.1 * p.2 t ∂ν := by
      rw [← integral_sub]
      · congr 1; ext p; ring
      · exact (integrable_const (1:ℝ)).mul_prod htg_int
      · exact hg_int.mul_prod ht_int
    have e2 : ∫ p, (1:ℝ) * (p.2 t * g p.2) ∂ν = (∫ _x, (1:ℝ) ∂μ) * ∫ y, y t * g y ∂μ :=
      integral_prod_mul (fun _ => (1:ℝ)) (fun y : Path T => y t * g y)
    have e3 : ∫ p, g p.1 * p.2 t ∂ν = (∫ x, g x ∂μ) * ∫ y, y t ∂μ :=
      integral_prod_mul g (fun y : Path T => y t)
    rw [e1, e2, e3, hcent t]
    simp
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Path T × Path T) × ℝ → ℝ, ∀ q, Φ q =
      D (Real.cos q.2 • q.1.1 + Real.sin q.2 • q.1.2) (-Real.sin q.2 • q.1.1 + Real.cos q.2 • q.1.2)
        * q.1.2 t := ⟨_, fun _ => rfl⟩
  have hΦc : Continuous Φ := by
    rw [funext hΦ]; fun_prop
  have hfinI : IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) (Real.pi/2))) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hΦint : Integrable Φ (ν.prod (volume.restrict (Set.Ioc (0:ℝ) (Real.pi/2)))) := by
    have G1 : Integrable (fun p : Path T × Path T => B * M * (‖p.1‖ * ‖p.2‖ + 1 * ‖p.2‖ ^ 2)) ν :=
      ((hn1.mul_prod hn1).add ((integrable_const (1:ℝ)).mul_prod hn2)).const_mul (B * M)
    refine (G1.mul_prod (integrable_const (1:ℝ))).mono' hΦc.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [hΦ]
    refine (hDb _ _ _).trans ?_
    have h1 := OMA.Helper.rot_norm_le q.1.1 q.1.2 q.2
    have h2 := q.1.2.norm_coe_le_norm t
    show _ ≤ B * M * (‖q.1.1‖ * ‖q.1.2‖ + 1 * ‖q.1.2‖ ^ 2) * 1
    calc B * M * (‖-Real.sin q.2 • q.1.1 + Real.cos q.2 • q.1.2‖ * ‖q.1.2 t‖)
        ≤ B * M * ((‖q.1.1‖ + ‖q.1.2‖) * ‖q.1.2‖) := by gcongr
      _ = _ := by ring
  have hS : ∫ p, (g p.2 - g p.1) * p.2 t ∂ν =
      ∫ θ in Set.Ioc (0:ℝ) (Real.pi/2), ∫ p, Φ (p, θ) ∂ν := by
    have : ∀ p : Path T × Path T, (g p.2 - g p.1) * p.2 t =
        ∫ θ in Set.Ioc (0:ℝ) (Real.pi/2), Φ (p, θ) := by
      intro p
      rw [hFTC p.1 p.2, intervalIntegral.integral_of_le (by positivity), ← integral_mul_const]
      simp only [hΦ]
    rw [integral_congr_ae (ae_of_all _ this)]
    exact integral_integral_swap (f := fun p θ => Φ (p, θ)) hΦint
  set C := ∫ q, D q.1 q.2 * q.2 t ∂ν with hC
  have hint1 : Integrable (fun q : Path T × Path T => D q.1 q.2 * q.1 t) ν := by
    refine ((hn1.mul_prod hn1).const_mul (B * M)).mono'
      (by fun_prop : Continuous (fun q : Path T × Path T => D q.1 q.2 * q.1 t)).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    refine (hDb _ _ _).trans ?_
    have h2 := q.1.norm_coe_le_norm t
    show _ ≤ B * M * (‖q.1‖ * ‖q.2‖)
    calc B * M * (‖q.2‖ * ‖q.1 t‖) ≤ B * M * (‖q.2‖ * ‖q.1‖) := by gcongr
      _ = _ := by ring
  have hint2 : Integrable (fun q : Path T × Path T => D q.1 q.2 * q.2 t) ν := by
    refine (((integrable_const (1:ℝ)).mul_prod hn2).const_mul (B * M)).mono'
      (by fun_prop : Continuous (fun q : Path T × Path T => D q.1 q.2 * q.2 t)).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    refine (hDb _ _ _).trans ?_
    have h2 := q.2.norm_coe_le_norm t
    show _ ≤ B * M * (1 * ‖q.2‖ ^ 2)
    calc B * M * (‖q.2‖ * ‖q.2 t‖) ≤ B * M * (‖q.2‖ * ‖q.2‖) := by gcongr
      _ = _ := by ring
  have hA : ∫ q, D q.1 q.2 * q.1 t ∂ν = 0 := by
    rw [integral_prod _ hint1]
    simp only [integral_mul_const, hDzero, zero_mul, integral_zero]
  have hθ : ∀ θ : ℝ, ∫ p, Φ (p, θ) ∂ν = Real.cos θ * C := by
    intro θ
    obtain ⟨F, hF⟩ : ∃ F : Path T × Path T → ℝ, ∀ q, F q =
        Real.sin θ * (D q.1 q.2 * q.1 t) + Real.cos θ * (D q.1 q.2 * q.2 t) := ⟨_, fun _ => rfl⟩
    have hFc : Continuous F := by rw [funext hF]; fun_prop
    have hcomp : ∀ p, Φ (p, θ) = F (ContinuousLinearMap.rotation θ p) := by
      intro p
      have key : p.2 t = Real.sin θ * (Real.cos θ • p.1 + Real.sin θ • p.2) t
          + Real.cos θ * (-Real.sin θ • p.1 + Real.cos θ • p.2) t := by
        simp only [ContinuousMap.add_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        linear_combination (-(p.2 t)) * Real.sin_sq_add_cos_sq θ
      rw [hΦ, hF, ContinuousLinearMap.rotation_apply]
      dsimp only
      rw [key]
      ring
    calc ∫ p, Φ (p, θ) ∂ν = ∫ p, F (ContinuousLinearMap.rotation θ p) ∂ν :=
          integral_congr_ae (ae_of_all _ hcomp)
      _ = ∫ q, F q ∂(ν.map (ContinuousLinearMap.rotation θ)) :=
          (integral_map (ContinuousLinearMap.rotation θ).continuous.aemeasurable
            hFc.aestronglyMeasurable).symm
      _ = ∫ q, F q ∂ν := by rw [hrot θ]
      _ = Real.sin θ * ∫ q, D q.1 q.2 * q.1 t ∂ν + Real.cos θ * C := by
          rw [integral_congr_ae (ae_of_all _ hF)]
          rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
            integral_const_mul]
      _ = Real.cos θ * C := by rw [hA]; ring
  have hCval : C = ∫ s, covarianceKernel μ t s * (∫ x, density x s ∂μ) ∂τ := by
    have hint3 : Integrable (Function.uncurry fun (q : Path T × Path T) (s : Time T) =>
        density q.1 s * (q.2 s * q.2 t)) (ν.prod τ) := by
      have G : Integrable (fun p : Path T × Path T => B * (1 * ‖p.2‖ ^ 2)) ν :=
        ((integrable_const (1:ℝ)).mul_prod hn2).const_mul B
      refine (G.mul_prod (integrable_const (1:ℝ))).mono' ?_ (ae_of_all _ fun q => ?_)
      · have h1 : Continuous (fun q : (Path T × Path T) × Time T => density q.1.1 q.2) :=
          hdc.comp (f := fun q : (Path T × Path T) × Time T => (q.1.1, q.2)) (by fun_prop)
        have h2 : Continuous (fun q : (Path T × Path T) × Time T => q.1.2 q.2) :=
          continuous_eval.comp
            (f := fun q : (Path T × Path T) × Time T => (q.1.2, q.2)) (by fun_prop)
        exact (h1.mul (h2.mul ((hev t).comp (by fun_prop)))).aestronglyMeasurable
      · show ‖density q.1.1 q.2 * (q.1.2 q.2 * q.1.2 t)‖ ≤ B * (1 * ‖q.1.2‖ ^ 2) * 1
        have h1 := q.1.2.norm_coe_le_norm q.2
        have h2 := q.1.2.norm_coe_le_norm t
        have h3 : ‖density q.1.1 q.2‖ ≤ B := by rw [Real.norm_eq_abs]; exact hB _ _
        rw [norm_mul, norm_mul]
        calc ‖density q.1.1 q.2‖ * (‖q.1.2 q.2‖ * ‖q.1.2 t‖) ≤ B * (‖q.1.2‖ * ‖q.1.2‖) := by
              gcongr
          _ = _ := by ring
    calc C = ∫ q, ∫ s, density q.1 s * (q.2 s * q.2 t) ∂τ ∂ν := by
          rw [hC]
          refine integral_congr_ae (ae_of_all _ fun q => ?_)
          dsimp only
          rw [hfd, ← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          dsimp only
          ring
      _ = ∫ s, ∫ q, density q.1 s * (q.2 s * q.2 t) ∂ν ∂τ := integral_integral_swap hint3
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          have := integral_prod_mul (μ := μ) (ν := μ) (fun a => density a s)
            (fun b : Path T => b s * b t)
          refine this.trans ?_
          unfold covarianceKernel
          rw [mul_comm]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun b => ?_)
          dsimp only
          ring
  rw [hL, hS]
  have : ∫ θ in Set.Ioc (0:ℝ) (Real.pi/2), ∫ p, Φ (p, θ) ∂ν = C := by
    simp_rw [hθ]
    rw [integral_mul_const, ← intervalIntegral.integral_of_le (by positivity), integral_cos]
    simp
  rw [this, hCval]
