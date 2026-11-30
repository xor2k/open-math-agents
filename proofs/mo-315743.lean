import OMAStatements.S_mo_315743

namespace OMA_mo_315743

open OMA.S_mo_315743
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- A finite convex hull contains the ball exactly when its support dominates that of the ball. -/
private theorem hull_iff_support {d : ℕ} {s : Set (Space d)} (hs : s.Finite)
    {t : ℝ} (ht : 0 ≤ t) :
    Metric.closedBall (0 : Space d) t ⊆ convexHull ℝ s ↔
      ∀ x : Space d, ∃ v ∈ s, t * ‖x‖ ≤ inner ℝ v x := by
  constructor
  · intro h x
    let y := (t / ‖x‖) • x
    have hy : y ∈ Metric.closedBall (0 : Space d) t := by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hx : x = 0
      · simpa [y, hx] using ht
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
    have hyx : inner ℝ y x = t * ‖x‖ := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [show y = (t / ‖x‖) • x from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp
    by_contra! hmiss
    let f := (innerSL ℝ x).toLinearMap
    have hf (w : Space d) : f w = inner ℝ w x := by change inner ℝ x w = _; exact real_inner_comm _ _
    have hsub : s ⊆ {w | f w < t * ‖x‖} := fun w hw => by
      simpa only [mem_ofPred_eq, hf] using hmiss w hw
    have := convexHull_min hsub (convex_halfSpace_lt f.isLinear _) (h hy)
    exact (lt_irrefl _) (by simpa only [mem_ofPred_eq, hf, hyx] using this)
  · intro h y hy
    by_contra hy'
    obtain ⟨f, c, hc, hcy⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ s)
        (hs.isCompact_convexHull ℝ).isClosed hy'
    let x := (InnerProductSpace.toDual ℝ (Space d)).symm f
    have hf (w : Space d) : f w = inner ℝ w x :=
      (InnerProductSpace.toDual_symm_apply).symm.trans (real_inner_comm _ _)
    obtain ⟨v, hv, hx⟩ := h x
    have hy' : ‖y‖ ≤ t := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hle : inner ℝ y x ≤ t * ‖x‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy' (norm_nonneg _))
    have hsep : f v < f y := (hc v (subset_convexHull ℝ s hv)).trans hcy
    rw [hf, hf] at hsep
    exact (not_lt_of_ge (hle.trans hx)) hsep

private theorem ordinary_iff {d m : ℕ} (v : Fin m → Space d) {t : ℝ} (ht : 0 ≤ t) :
    OrdinaryBall v t ↔ ∀ x, ∃ i, t * ‖x‖ ≤ inner ℝ (v i) x := by
  unfold OrdinaryBall
  simp only [hull_iff_support (finite_range v) ht, exists_range_iff]

private theorem symmetric_iff {d m : ℕ} (v : Fin m → Space d) {t : ℝ} (ht : 0 ≤ t) :
    ContainsBall v t ↔ ∀ x, ∃ i, t * ‖x‖ ≤ |inner ℝ (v i) x| := by
  rw [ContainsBall, symHull, hull_iff_support ((finite_range v).union (finite_range _)) ht]
  constructor
  · intro h x
    obtain ⟨w, hw, hle⟩ := h x
    rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, hle.trans (le_abs_self _)⟩
    · rw [inner_neg_left] at hle
      exact ⟨i, hle.trans (neg_le_abs _)⟩
  · intro h x
    obtain ⟨i, hi⟩ := h x
    by_cases hn : 0 ≤ inner ℝ (v i) x
    · exact ⟨v i, Or.inl (mem_range_self i), by rwa [abs_of_nonneg hn] at hi⟩
    · exact ⟨-v i, Or.inr (mem_range_self (f := fun i => -v i) i), by
        simpa [abs_of_neg (lt_of_not_ge hn)] using hi⟩

private theorem ordinary_unit_iff {d m : ℕ} (v : Fin m → Space d) {t : ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) :
    OrdinaryBall v t ↔ ∀ u, ‖u‖ = 1 → ∃ i, t ≤ inner ℝ (v i) u := by
  rw [ordinary_iff v ht]
  constructor
  · intro h u hu
    simpa [hu] using h u
  · intro h x
    by_cases hx : x = 0
    · exact ⟨⟨0, hm⟩, by simp [hx]⟩
    · have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨i, hi⟩ := h (‖x‖⁻¹ • x) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne'])
      rw [real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ hp] at hi
      exact ⟨i, hi⟩


private theorem cap_miss_product {d m : ℕ} {R : ℝ} (ν : Measure (Shell d R))
    [IsProbabilityMeasure ν] (u : Space d) (s : ℝ) :
    (sphereRows ν m).real {z | ∀ i, inner ℝ (z i : Space d) u < s} = (miss ν u s)^m := by
  let C : Set (Shell d R) := {z | inner ℝ (z : Space d) u < s}
  have hC : {z : Fin m → Shell d R | ∀ i, inner ℝ (z i : Space d) u < s} =
      Set.univ.pi (fun _ => C) := by
    ext z
    simp [C]
  simp [hC, C, sphereRows, miss, measureReal_def, Measure.pi_pi, ENNReal.toReal_pow]

private theorem measurable_cap_miss {d m : ℕ} {R : ℝ} (u : Space d) (s : ℝ) :
    MeasurableSet {z : Fin m → Shell d R | ∀ i, inner ℝ (z i : Space d) u < s} := by
  have hC : {z : Fin m → Shell d R | ∀ i, inner ℝ (z i : Space d) u < s} =
      Set.univ.pi (fun _ => {z : Shell d R | inner ℝ (z : Space d) u < s}) := by
    ext z
    simp
  rw [hC]
  exact MeasurableSet.univ_pi fun _ => measurableSet_lt (by fun_prop) measurable_const

/-- A missed direction gives the upper bound, and covering the net gives the lower bound. -/
private theorem sphere_estimates : SphereEstimates := by
  intro d m R t ν _ hm _ ht
  let μ := sphereRows ν m
  have : IsProbabilityMeasure μ := by
    dsimp [μ, sphereRows]
    infer_instance
  let A : Set (Fin m → Shell d R) := {z | OrdinaryBall (fun i => (z i : Space d)) t}
  change (∀ u : Space d, ‖u‖ = 1 → μ.real A ≤ 1 - (miss ν u t)^m) ∧ _
  constructor
  · intro u hu
    let B : Set (Fin m → Shell d R) := {z | ∀ i, inner ℝ (z i : Space d) u < t}
    have hsub : A ⊆ Bᶜ := by
      intro z hz hB
      obtain ⟨i, hi⟩ := (ordinary_unit_iff _ hm ht).mp hz u hu
      exact (not_lt_of_ge hi) (hB i)
    calc
      μ.real A ≤ μ.real Bᶜ := measureReal_mono hsub
      _ = 1 - (miss ν u t)^m := by
        rw [measureReal_compl (measurable_cap_miss u t), probReal_univ, cap_miss_product]
  · intro k a ε _ hnet
    let B : Fin k → Set (Fin m → Shell d R) :=
      fun j => {z | ∀ i, inner ℝ (z i : Space d) (a j) < t + R * ε}
    have hsub : (⋃ j, B j)ᶜ ⊆ A := by
      intro z hz
      apply (ordinary_unit_iff _ hm ht).mpr
      intro u hu
      obtain ⟨j, hj⟩ := hnet u hu
      have hmiss : ¬ ∀ i, inner ℝ (z i : Space d) (a j) < t + R * ε :=
        fun h => hz (mem_iUnion.mpr ⟨j, h⟩)
      push Not at hmiss
      obtain ⟨i, hi⟩ := hmiss
      have hnorm : ‖(z i : Space d)‖ = R := by
        simpa only [Metric.mem_sphere, dist_zero_right] using (z i).property
      have hip := real_inner_le_norm (z i : Space d) (a j - u)
      rw [inner_sub_right, hnorm] at hip
      have hR : 0 ≤ R := hnorm ▸ norm_nonneg _
      exact ⟨i, by linarith [mul_le_mul_of_nonneg_left hj hR]⟩
    change 1 - ∑ j, (miss ν (a j) (t + R * ε))^m ≤ μ.real A
    calc
      1 - ∑ j, (miss ν (a j) (t + R * ε))^m ≤ 1 - μ.real (⋃ j, B j) := by
        apply sub_le_sub_left
        simpa only [B, μ, cap_miss_product] using (measureReal_iUnion_fintype_le (μ := μ) B)
      _ = μ.real (⋃ j, B j)ᶜ := by
        rw [measureReal_compl (MeasurableSet.iUnion fun j => measurable_cap_miss (a j) _),
          probReal_univ]
      _ ≤ μ.real A := measureReal_mono hsub


private noncomputable def direction {d : ℕ} (x : Space d) : Space d :=
  ‖x‖⁻¹ • x

private theorem measurable_direction {d : ℕ} : Measurable (@direction d) := by
  unfold direction
  fun_prop

private theorem angular_product (d m : ℕ) :
    (gaussianRows d m).map unitRows = Measure.pi (fun _ : Fin m => angularLaw d) := by
  have : IsProbabilityMeasure (angularLaw d) :=
    Measure.isProbabilityMeasure_map measurable_direction.aemeasurable
  exact Measure.pi_map_pi (fun _ => measurable_direction.aemeasurable)

private theorem stdGaussian_zero (d : ℕ) (hd : 0 < d) :
    stdGaussian (Space d) {0} = 0 := by
  let i : Fin d := ⟨0, hd⟩
  have h₀ : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  apply le_antisymm _ bot_le
  refine (measure_mono (t := Function.eval i ⁻¹' ({0} : Set ℝ)) ?_).trans_eq
    (Measure.pi_eval_preimage_null _ h₀)
  intro x hx
  have hx' : WithLp.toLp 2 x = (0 : Space d) := hx
  have := congrArg (fun y : Space d => y i) hx'
  simpa using this

private theorem angular_sampling : AngularSampling := by
  intro d hd
  refine ⟨?_, ?_, angular_product d⟩
  · have hs : MeasurableSet {x : Space d | ‖x‖ = 1} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    change ∀ᵐ x ∂(stdGaussian (Space d)).map direction, ‖x‖ = 1
    rw [ae_map_iff measurable_direction.aemeasurable hs]
    have hn : ∀ᵐ x ∂stdGaussian (Space d), x ≠ 0 := by
      rw [ae_iff]
      simpa using stdGaussian_zero d hd
    filter_upwards [hn] with x hx
    rw [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · intro U
    change ((stdGaussian (Space d)).map direction).map U = _
    have hU : Measurable (U : Space d → Space d) := U.continuous.measurable
    have hc : (U : Space d → Space d) ∘ direction = direction ∘ U := by
      funext x
      simp [direction]
    rw [Measure.map_map hU measurable_direction, hc, ← Measure.map_map measurable_direction hU,
      stdGaussian_map]
    rfl


/-- Multiplication by the quadratic exponential changes the Gaussian variance from one to two. -/
private theorem gaussian_square_density (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (x^2 / 4) =
      Real.sqrt 2 * gaussianPDFReal 0 2 x := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, NNReal.coe_ofNat, mul_one]
  rw [mul_assoc, ← Real.exp_add, show -(x ^ 2) / 2 + x ^ 2 / 4 =
      -(x ^ 2) / (2 * 2) by ring, ← mul_assoc]
  congr 1
  rw [mul_comm (2 * Real.pi) 2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi),
    Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  rw [Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem gaussian_square_moment :
    Integrable (fun x : ℝ => Real.exp (x^2 / 4)) (gaussianReal 0 1) ∧
      (∫ x : ℝ, Real.exp (x^2 / 4) ∂gaussianReal 0 1) = Real.sqrt 2 := by
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    apply (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mpr
    simpa only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      smul_eq_mul, gaussian_square_density] using
      (integrable_gaussianPDFReal 0 2).const_mul (Real.sqrt 2)
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, gaussian_square_density]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (by norm_num), mul_one]

private theorem gaussian_norm_moment (d : ℕ) :
    Integrable (fun x : Space d => Real.exp (‖x‖^2 / 4)) (stdGaussian (Space d)) ∧
      (∫ x : Space d, Real.exp (‖x‖^2 / 4) ∂stdGaussian (Space d)) = (Real.sqrt 2)^d := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  let μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  have he : MeasurePreserving e μ (stdGaussian (Space d)) :=
    ⟨e.measurable, map_pi_eq_stdGaussian⟩
  have hf (x : Fin d → ℝ) :
      Real.exp (‖e x‖^2 / 4) = ∏ i, Real.exp ((x i)^2 / 4) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div, Real.exp_sum]
    rfl
  constructor
  · rw [← he.integrable_comp_emb e.measurableEmbedding]
    simp_rw [Function.comp_def, hf]
    exact Integrable.fintype_prod (fun _ => gaussian_square_moment.1)
  · rw [← he.integral_comp']
    simp_rw [hf]
    rw [show μ = Measure.pi (fun _ : Fin d => gaussianReal 0 1) from rfl,
      integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (x^2 / 4)), gaussian_square_moment.2, Fintype.card_fin]

private theorem gaussian_tail (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (stdGaussian (Space d)).real {x | R < ‖x‖} ≤
      (Real.sqrt 2)^d / Real.exp (R^2 / 4) := by
  have hm := gaussian_norm_moment d
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le).trans
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) hm.1
      (Real.exp (R^2 / 4))).trans_eq hm.2)
  intro x hx
  change R < ‖x‖ at hx
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖x‖ - R)])


private theorem measurable_containsBall {d m : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet {v : Fin m → Space d | ContainsBall v t} := by
  apply IsClosed.measurableSet
  have heq : {v : Fin m → Space d | ContainsBall v t} =
      ⋂ x : Space d, ⋃ i : Fin m, {v : Fin m → Space d | t * ‖x‖ ≤ |inner ℝ (v i) x|} := by
    ext v
    simpa only [mem_ofPred_eq, mem_iInter, mem_iUnion] using symmetric_iff v ht
  rw [heq]
  exact isClosed_iInter fun x => isClosed_iUnion_of_finite fun i =>
    isClosed_le continuous_const (by fun_prop)

private theorem normalized_containsBall {d m : ℕ} {v : Fin m → Space d} {t R : ℝ}
    (ht : 0 ≤ t) (hR : 0 < R) (hv : ∀ i, ‖v i‖ ≤ R) (h : ContainsBall v t) :
    ContainsBall (unitRows v) (t / R) := by
  apply (symmetric_iff _ (div_nonneg ht hR.le)).mpr
  intro x
  obtain ⟨i, hi⟩ := (symmetric_iff _ ht).mp h x
  refine ⟨i, ?_⟩
  have hdiv : t / R * ‖x‖ ≤ |inner ℝ (v i) x| / R := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hi hR.le
  by_cases hz : v i = 0
  · simpa [unitRows, hz] using hdiv
  · rw [unitRows, real_inner_smul_left, abs_mul, abs_of_nonneg (by positivity),
      ← div_eq_inv_mul]
    exact hdiv.trans (div_le_div_of_nonneg_left (abs_nonneg _) (norm_pos_iff.mpr hz) (hv i))

private theorem gaussian_estimate : GaussianEstimate := by
  intro d m t δ _ hm ht hδ hδ₁
  dsimp only
  let R := normalCutoff d m δ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hratio : 1 < (m : ℝ) / δ := (lt_div_iff₀ hδ).mpr (by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith)
  have hlog : 0 < Real.log ((m : ℝ) / δ) := Real.log_pos hratio
  have hrad : 0 < 2 * (d : ℝ) * Real.log 2 + 4 * Real.log ((m : ℝ) / δ) := by
    have hn : 0 ≤ 2 * (d : ℝ) * Real.log 2 := by positivity
    linarith
  have hR : 0 < R := Real.sqrt_pos.2 hrad
  refine ⟨hR, ?_⟩
  have hmom : (Real.sqrt 2)^d / Real.exp (R^2 / 4) = δ / m := by
    have hs : R^2 = 2 * (d : ℝ) * Real.log 2 + 4 * Real.log ((m : ℝ) / δ) :=
      Real.sq_sqrt hrad.le
    have hpow : (Real.sqrt 2)^d = Real.exp ((d : ℝ) * Real.log 2 / 2) := by
      rw [show (d : ℝ) * Real.log 2 / 2 = (d : ℝ) * (Real.log 2 / 2) by ring,
        Real.exp_nat_mul, ← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.exp_log (by positivity)]
    rw [hs, show (2 * (d : ℝ) * Real.log 2 + 4 * Real.log ((m : ℝ) / δ)) / 4 =
      (d : ℝ) * Real.log 2 / 2 + Real.log ((m : ℝ) / δ) by ring,
      Real.exp_add, Real.exp_log (by positivity), hpow]
    field_simp [Real.exp_ne_zero]
  let μ := gaussianRows d m
  let A : Set (Fin m → Space d) := {v | ContainsBall v t}
  let C : Set (Fin m → Space d) := {v | ContainsBall v (t / R)}
  let B : Fin m → Set (Fin m → Space d) := fun i => {v | R < ‖v i‖}
  let T : Set (Space d) := {x | R < ‖x‖}
  have hT : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  have hbad (i : Fin m) : μ.real (B i) ≤ δ / m := by
    change μ.real (Function.eval i ⁻¹' T) ≤ _
    have he : MeasurePreserving (Function.eval i) μ (stdGaussian (Space d)) :=
      measurePreserving_eval _ i
    rw [← map_measureReal_apply he.measurable hT, he.map_eq]
    exact (gaussian_tail d hR.le).trans_eq hmom
  have hbadAll : μ.real (⋃ i, B i) ≤ δ := by
    calc
      _ ≤ ∑ i, μ.real (B i) := measureReal_iUnion_fintype_le B
      _ ≤ ∑ _ : Fin m, δ / (m : ℝ) := Finset.sum_le_sum fun i _ => hbad i
      _ = δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  have hsub : A ⊆ unitRows ⁻¹' C ∪ ⋃ i, B i := by
    intro v hv
    by_cases h : v ∈ ⋃ i, B i
    · exact Or.inr h
    · apply Or.inl
      exact normalized_containsBall ht hR
        (fun i => le_of_not_gt fun hi => h (mem_iUnion.mpr ⟨i, hi⟩)) hv
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ, gaussianRows]
    infer_instance
  have hle := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  have hmeas : Measurable (unitRows : (Fin m → Space d) → Fin m → Space d) :=
    measurable_pi_lambda _ fun i => measurable_direction.comp (measurable_pi_apply i)
  rw [← map_measureReal_apply hmeas (measurable_containsBall (div_nonneg ht hR.le)),
    angular_product] at hle
  exact sub_le_iff_le_add.mpr (hle.trans (add_le_add_right hbadAll _))


private def signs {d : ℕ} (b : Fin d → Bool) : Space d :=
  WithLp.toLp 2 (fun j => if b j then (1 : ℝ) else -1)

private theorem norm_signs {d : ℕ} (b : Fin d → Bool) : ‖signs b‖ = Real.sqrt d := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
  have h (j : Fin d) : (signs b j)^2 = 1 := by
    change (if b j then (1 : ℝ) else -1)^2 = 1
    cases b j <;> norm_num
  simp [h]

/-- The exponential sum over sign vectors factors into a product of hyperbolic cosines. -/
private theorem sign_exponential_sum {d : ℕ} (v : Space d) (l : ℝ) :
    (∑ b : Fin d → Bool, Real.exp (l * inner ℝ v (signs b))) ≤
      (2 : ℝ)^d * Real.exp (l^2 * ‖v‖^2 / 2) := by
  classical
  let f (j : Fin d) (b : Bool) := Real.exp (l * v j * (if b then (1 : ℝ) else -1))
  have he (b : Fin d → Bool) :
      Real.exp (l * inner ℝ v (signs b)) = ∏ j, f j (b j) := by
    rw [PiLp.inner_apply, Finset.mul_sum, Real.exp_sum]
    congr 1
    funext j
    change Real.exp (l * ((if b j then (1 : ℝ) else -1) * v j)) =
      Real.exp (l * v j * (if b j then (1 : ℝ) else -1))
    congr 1
    ring
  simp_rw [he]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ f]
  have hc (j : Fin d) : (∑ b : Bool, f j b) = 2 * Real.cosh (l * v j) := by
    rw [Real.cosh_eq, Fintype.sum_bool]
    simp [f]
    ring
  simp_rw [hc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  rw [show l^2 * ‖v‖^2 / 2 = ∑ j, (l * v j)^2 / 2 by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring, Real.exp_sum]
  exact Finset.prod_le_prod (fun j _ => (Real.cosh_pos _).le)
    (fun j _ => Real.cosh_le_exp_half_sq _)

private theorem vertex_bound {d m : ℕ} (v : Fin m → Space d) {R t : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hv : ∀ i, ‖v i‖ ≤ R)
    (h : ContainsBall v t) :
    Real.exp ((d : ℝ) * t^2 / (2 * R^2)) ≤ 2 * (m : ℝ) := by
  classical
  let L : ℝ := t * Real.sqrt d / R^2
  let a : ℝ := t * Real.sqrt d
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let F (i : Fin m) (b : Fin d → Bool) :=
    Real.exp (L * inner ℝ (v i) (signs b)) + Real.exp (L * inner ℝ (-v i) (signs b))
  have hpoint (b : Fin d → Bool) : Real.exp (L * a) ≤ ∑ i, F i b := by
    obtain ⟨i, hi⟩ := (symmetric_iff _ ht.le).mp h (signs b)
    rw [norm_signs] at hi
    have hexp : Real.exp (L * a) ≤ F i b := by
      by_cases hn : 0 ≤ inner ℝ (v i) (signs b)
      · rw [abs_of_nonneg hn] at hi
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hL)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_neg (lt_of_not_ge hn)] at hi
        have hn' : a ≤ inner ℝ (-v i) (signs b) := by simpa using hi
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn' hL)).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
    exact hexp.trans (Finset.single_le_sum (f := fun j => F j b) (fun j _ => by dsimp [F]; positivity) (Finset.mem_univ i))
  have hterm (w : Space d) (hw : ‖w‖ ≤ R) :
      (∑ b : Fin d → Bool, Real.exp (L * inner ℝ w (signs b))) ≤
        (2 : ℝ)^d * Real.exp (L^2 * R^2 / 2) := by
    refine (sign_exponential_sum w L).trans ?_
    gcongr
  have htotal : (2 : ℝ)^d * Real.exp (L * a) ≤
      (2 * (m : ℝ)) * ((2 : ℝ)^d * Real.exp (L^2 * R^2 / 2)) := by
    calc
      _ = ∑ _ : Fin d → Bool, Real.exp (L * a) := by
        simp [Nat.cast_pow, nsmul_eq_mul]
      _ ≤ ∑ b : Fin d → Bool, ∑ i, F i b := Finset.sum_le_sum fun b _ => hpoint b
      _ = ∑ i, ∑ b : Fin d → Bool, F i b := Finset.sum_comm
      _ ≤ ∑ _ : Fin m, ((2 : ℝ)^d * Real.exp (L^2 * R^2 / 2) +
              (2 : ℝ)^d * Real.exp (L^2 * R^2 / 2)) := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.sum_add_distrib).le.trans
          (add_le_add (hterm (v i) (hv i)) (hterm (-v i) (by simpa using hv i)))
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hcancel : Real.exp (L * a) ≤ (2 * (m : ℝ)) * Real.exp (L^2 * R^2 / 2) :=
    (mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ)^d)).mp
      (by simpa only [mul_left_comm, mul_comm, mul_assoc] using htotal)
  have he := (div_le_iff₀ (Real.exp_pos (L^2 * R^2 / 2))).mpr hcancel
  rw [← Real.exp_sub] at he
  have hexponent : L * a - L^2 * R^2 / 2 = (d : ℝ) * t^2 / (2 * R^2) := by
    calc
      _ = t^2 * (Real.sqrt d)^2 / (2 * R^2) := by
        dsimp [L, a]
        field_simp
        ring
      _ = _ := by rw [Real.sq_sqrt (by positivity), mul_comm (t^2)]
  rwa [hexponent] at he

end OMA_mo_315743

open OMA_mo_315743 in
theorem OMA.solution : type_of% @OMA.S_mo_315743.main := by
  refine ⟨?_, ?_, sphere_estimates, gaussian_estimate, angular_sampling⟩
  · intro d m v t _ ht
    exact ⟨ordinary_iff v ht, symmetric_iff v ht⟩
  · intro d m v R t _ hR ht hv h
    exact vertex_bound v hR ht hv h
