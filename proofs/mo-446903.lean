import OMAStatements.S_mo_446903

open MeasureTheory ProbabilityTheory Set OMA.S_mo_446903

private theorem circle_integrable {f : T → ℝ} (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private noncomputable def haarIntegral : C(T, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂AddCircle.haarAddCircle
      map_add' := fun f g => integral_add (circle_integrable f.continuous) (circle_integrable g.continuous)
      map_smul' := fun c f => integral_smul c (fun x => f x) }
    1 (by
      intro f
      simp only [one_mul]
      calc
        ‖∫ x, f x ∂AddCircle.haarAddCircle‖
            ≤ ∫ x, ‖f x‖ ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : T, ‖f‖ ∂AddCircle.haarAddCircle :=
          integral_mono (circle_integrable f.continuous.norm)
            (integrable_const _) (ContinuousMap.norm_coe_le_norm f)
        _ = ‖f‖ := by simp)

private noncomputable def spatialMean : V →L[ℝ] ℝ :=
  haarIntegral.comp ((ContinuousLinearMap.proj 0).comp smoothJets.subtypeL)

private theorem spatialMean_eq (v : V) : spatialMean v = mean v := rfl

private theorem spatialMean_one : spatialMean oneJet = 1 := by
  rw [spatialMean_eq]
  simp [mean, oneJet]

private theorem sizeSq_one : sizeSq oneJet = 1 := by
  simp [sizeSq, oneJet]

private theorem integral_centered_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) (c : ℝ) :
    Integrable (fun x => (f x - c) ^ 2) μ ∧
      (∫ x, (f x - c) ^ 2 ∂μ) = (∫ x, (f x) ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + c ^ 2 := by
  have heq : (fun x => (f x - c) ^ 2) = fun x => (f x) ^ 2 - (2 * c) * f x + c ^ 2 := by
    funext x
    ring
  have hg : Integrable (fun x => (2 * c) * f x) μ := hf.const_mul _
  rw [heq]
  refine ⟨(hf2.sub hg).add (integrable_const _), ?_⟩
  calc
    (∫ x, (f x) ^ 2 - (2 * c) * f x + c ^ 2 ∂μ) =
        (∫ x, (f x) ^ 2 - (2 * c) * f x ∂μ) + (∫ _ : α, c ^ 2 ∂μ) :=
      integral_add (hf2.sub hg) (integrable_const _)
    _ = _ := by rw [integral_sub hf2 hg, integral_const_mul]; simp

private theorem spatialMean_bound (w : V) (hw : sizeSq w ≤ 1) : |spatialMean w| ≤ 1 := by
  let f : T → ℝ := w.val 0
  have hf : Continuous f := (w.val 0).continuous
  have h := (integral_centered_sq (μ := AddCircle.haarAddCircle)
    (circle_integrable hf) (circle_integrable (hf.pow 2))
    (mean w)).2
  have hnonneg : 0 ≤ ∫ x : T, (f x - mean w) ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ => sq_nonneg _
  rw [h] at hnonneg
  change 0 ≤ sizeSq w - 2 * mean w * mean w + mean w ^ 2 at hnonneg
  rw [spatialMean_eq, abs_le]
  constructor <;> nlinarith

private theorem dualSize_spatialMean (a : ℝ) :
    dualSize (⇑(a • spatialMean)) = |a| := by
  have hupper : ∀ w : {w : V // sizeSq w ≤ 1}, |(a • spatialMean) w.val| ≤ |a| := by
    intro w
    change |a * spatialMean w.val| ≤ |a|
    rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (spatialMean_bound _ w.property) (abs_nonneg a)
  have hw : sizeSq oneJet ≤ 1 := sizeSq_one.le
  have hone : |(a • spatialMean) oneJet| = |a| := by
    change |a * spatialMean oneJet| = |a|
    rw [spatialMean_one, mul_one]
  have hmem : |a| ∈ range (fun w : {w : V // sizeSq w ≤ 1} => |(a • spatialMean) w.val|) :=
    ⟨⟨oneJet, hw⟩, hone⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ (by rintro _ ⟨w, rfl⟩; exact hupper w))
    (le_csSup ⟨_, by rintro _ ⟨w, rfl⟩; exact hupper w⟩ hmem)

private noncomputable def constantJet : ℝ →L[ℝ] V :=
  ContinuousLinearMap.toSpanSingleton ℝ oneJet

private theorem gauss_eq : gauss = (gaussianReal 0 1).map constantJet := rfl

private theorem spatialMean_map : gauss.map spatialMean = gaussianReal 0 1 := by
  have h : spatialMean ∘ constantJet = id := by
    funext z
    change spatialMean (z • oneJet) = z
    simp [spatialMean_one]
  rw [gauss_eq, Measure.map_map spatialMean.continuous.measurable
    constantJet.continuous.measurable, h, Measure.map_id]

private theorem gauss_isGaussian : IsGaussian gauss := by
  rw [gauss_eq]
  exact isGaussian_map_of_measurable constantJet.continuous.measurable

private theorem gauss_centered (L : V →L[ℝ] ℝ) : ∫ v, L v ∂gauss = 0 := by
  rw [gauss_eq, integral_map constantJet.continuous.measurable.aemeasurable
    L.continuous.aestronglyMeasurable]
  change ∫ z, (L.comp constantJet) z ∂gaussianReal 0 1 = 0
  rw [integral_continuousLinearMap_gaussianReal, map_zero]

private theorem meanExp_integrable (t : ℝ) :
    Integrable (fun v => Real.exp (t * spatialMean v)) gauss := by
  have h : Integrable (fun x : ℝ => Real.exp (t * x)) (gauss.map spatialMean) := by
    rw [spatialMean_map]
    exact integrable_exp_mul_gaussianReal t
  exact h.comp_measurable spatialMean.continuous.measurable

private theorem meanExp_integral (t : ℝ) :
    (∫ v, Real.exp (t * spatialMean v) ∂gauss) = Real.exp (t ^ 2 / 2) := by
  calc
    _ = mgf (fun x : ℝ => x) (gauss.map spatialMean) t :=
      (integral_map spatialMean.continuous.measurable.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x))
          (gauss.map spatialMean))).symm
    _ = _ := by rw [spatialMean_map, mgf_fun_id_gaussianReal]; simp

/-- The exponential second moment grows faster than the square of the mean derivative. -/
private theorem exponential_gap (K : ℝ) (hK : 0 ≤ K) :
    let t := 2 * (K + 1)
    K * (t * Real.exp (t ^ 2 / 2)) <
      Real.sqrt (Real.exp ((2 * t) ^ 2 / 2) - (Real.exp (t ^ 2 / 2)) ^ 2) := by
  let t := 2 * (K + 1)
  change K * (t * Real.exp (t ^ 2 / 2)) <
    Real.sqrt (Real.exp ((2 * t) ^ 2 / 2) - (Real.exp (t ^ 2 / 2)) ^ 2)
  have ht : 0 < t := by dsimp [t]; positivity
  have hKt : K * t < t ^ 2 / 2 := by
    have h : K < t / 2 := by dsimp [t]; linarith
    nlinarith [mul_lt_mul_of_pos_right h ht]
  have hsq : (K * t) ^ 2 < (t ^ 2 / 2) ^ 2 :=
    pow_lt_pow_left₀ hKt (mul_nonneg hK ht.le) (by decide)
  have he : (t ^ 2 / 2 + 1) ^ 2 ≤ Real.exp (t ^ 2) := by
    calc
      (t ^ 2 / 2 + 1) ^ 2 ≤ (Real.exp (t ^ 2 / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (t ^ 2 / 2)) 2
      _ = Real.exp (t ^ 2) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have hlt : (K * t) ^ 2 < Real.exp (t ^ 2) - 1 := by
    nlinarith [sq_nonneg t]
  have hpos : 0 < (Real.exp (t ^ 2 / 2)) ^ 2 := by positivity
  apply Real.lt_sqrt_of_sq_lt
  calc
    (K * (t * Real.exp (t ^ 2 / 2))) ^ 2 = (K * t) ^ 2 * (Real.exp (t ^ 2 / 2)) ^ 2 := by ring
    _ < (Real.exp (t ^ 2) - 1) * (Real.exp (t ^ 2 / 2)) ^ 2 :=
      mul_lt_mul_of_pos_right hlt hpos
    _ = _ := by
      have hprod : Real.exp (t ^ 2) * (Real.exp (t ^ 2 / 2)) ^ 2 =
          Real.exp ((2 * t) ^ 2 / 2) := by
        rw [pow_two (Real.exp (t ^ 2 / 2)), ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [sub_mul, one_mul, hprod]

theorem OMA.solution : type_of% @OMA.S_mo_446903.main := by
  refine ⟨gauss_isGaussian, gauss_centered, spatialMean, spatialMean_eq, ?_⟩
  intro K hK
  let t := 2 * (K + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  let b := Real.exp (t ^ 2 / 2)
  let g : ℝ → ℝ := fun x => Real.exp (t * x) - b
  let D : V → V →L[ℝ] ℝ := fun v => (t * Real.exp (t * spatialMean v)) • spatialMean
  let : IsGaussian gauss := gauss_isGaussian
  have he := meanExp_integrable t
  have he_int : (∫ v, Real.exp (t * spatialMean v) ∂gauss) = b := meanExp_integral t
  have hpow (v : V) : (Real.exp (t * spatialMean v)) ^ 2 =
      Real.exp ((2 * t) * spatialMean v) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have he2 : Integrable (fun v => (Real.exp (t * spatialMean v)) ^ 2) gauss := by
    simpa only [hpow] using meanExp_integrable (2 * t)
  obtain ⟨hg2, hg2_int⟩ := integral_centered_sq he he2 b
  have hvariance : (∫ v, (g (spatialMean v)) ^ 2 ∂gauss) =
      Real.exp ((2 * t) ^ 2 / 2) - b ^ 2 := by
    change (∫ v, (Real.exp (t * spatialMean v) - b) ^ 2 ∂gauss) = _
    rw [hg2_int, he_int, show (∫ v, (Real.exp (t * spatialMean v)) ^ 2 ∂gauss) =
      Real.exp ((2 * t) ^ 2 / 2) by simpa only [hpow] using meanExp_integral (2 * t)]
    ring
  have hdual (v : V) : dualSize (D v) = t * Real.exp (t * spatialMean v) := by
    dsimp only [D]
    rw [dualSize_spatialMean, abs_of_nonneg (by positivity)]
  refine ⟨g, D, by dsimp [g]; fun_prop, ?_, he.sub (integrable_const b), ?_, hg2, ?_, ?_⟩
  · intro v w
    have hline : HasDerivAt (fun s : ℝ => spatialMean v + s * spatialMean w)
        (spatialMean w) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (spatialMean w)).const_add (spatialMean v) |>.congr_deriv
        (by simp)
    simpa [g, D, map_add, map_smul, smul_eq_mul, mul_left_comm, mul_comm, mul_assoc] using
      ((hline.const_mul t).exp.sub_const b)
  · change (∫ v, Real.exp (t * spatialMean v) - b ∂gauss) = 0
    rw [integral_sub he (integrable_const b), he_int]
    simp
  · simpa only [hdual] using he.const_mul t
  · simp only [hdual, integral_const_mul, he_int, hvariance]
    exact exponential_gap K hK
