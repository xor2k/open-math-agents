import OMAStatements.S_mo_376538

open MeasureTheory ProbabilityTheory
open OMA.S_mo_376538
open scoped NNReal

private lemma integrable_exp_quadratic_iff (a b : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-a * x ^ 2 + b * x)) ↔ 0 < a := by
  constructor
  · intro h
    have hr : Integrable (fun x : ℝ => Real.exp (-a * (-x) ^ 2 + b * (-x))) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable h
    have hs : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2 + b * x) +
        Real.exp (-a * (-x) ^ 2 + b * (-x))) := h.add hr
    apply integrable_exp_neg_mul_sq_iff.mp
    refine hs.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    by_cases hx : 0 ≤ b * x
    · exact le_add_of_le_of_nonneg
        (Real.exp_le_exp.mpr (le_add_of_nonneg_right hx)) (Real.exp_pos _).le
    · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
      rw [neg_sq, mul_neg]
      linarith
  · intro ha
    have h := (Integrable.comp_sub_right (integrable_exp_neg_mul_sq ha) (b / (2 * a))).mul_const
      (Real.exp (b ^ 2 / (4 * a)))
    convert h using 1
    ext x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring

private lemma integrable_exp_sq_gaussianReal_iff (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal m v) ↔
      2 * t * (v : ℝ) < 1 := by
  by_cases hv : v = 0
  · simp only [hv, gaussianReal_zero_var, NNReal.coe_zero, mul_zero, zero_lt_one, iff_true]
    exact integrable_dirac (by simp)
  have hvPos : 0 < (v : ℝ) := by exact_mod_cast pos_of_ne_zero hv
  rw [gaussianReal_of_var_ne_zero m hv,
    integrable_withDensity_iff (by unfold gaussianPDF; fun_prop)
      (ae_of_all _ fun x => by simp [gaussianPDF])]
  simp only [toReal_gaussianPDF]
  let d : ℝ := (2 * (v : ℝ))⁻¹
  let c : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(d * m ^ 2))
  have hc : 0 < c := by dsimp [c]; positivity
  have hdensity (x : ℝ) :
      Real.exp (t * x ^ 2) * gaussianPDFReal m v x =
        c * Real.exp (-(d - t) * x ^ 2 + (2 * d * m) * x) := by
    unfold c gaussianPDFReal
    conv_lhs => rw [mul_left_comm, ← Real.exp_add]
    conv_rhs => rw [mul_assoc, ← Real.exp_add]
    apply congrArg (fun q : ℝ => (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp q)
    rw [div_eq_mul_inv]
    change t * x ^ 2 + -(x - m) ^ 2 * d =
      -(d * m ^ 2) + (-(d - t) * x ^ 2 + 2 * d * m * x)
    ring
  simp_rw [hdensity]
  rw [integrable_const_mul_iff hc.ne'.isUnit, integrable_exp_quadratic_iff, sub_pos]
  dsimp [d]
  rw [← one_div, lt_div_iff₀ (by positivity : 0 < 2 * (v : ℝ))]
  rw [← mul_assoc, mul_comm t 2]

private lemma integrable_exp_sq_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : HasGaussianLaw Y P) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * Y ω ^ 2)) P ↔ 2 * t * Var[Y; P] < 1 := by
  let f : ℝ → ℝ := fun x => Real.exp (t * x ^ 2)
  change Integrable (f ∘ Y) P ↔ _
  rw [← integrable_map_measure (g := f) (by dsimp [f]; fun_prop) hY.aemeasurable,
    hY.map_eq_gaussianReal, integrable_exp_sq_gaussianReal_iff,
    Real.coe_toNNReal _ (variance_nonneg _ _)]

private lemma abs_signedSum_le {n : ℕ} (s : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
    |signedSum s x| ≤ absSum x := by
  unfold signedSum absSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  cases s i <;> simp [signWeight]

private lemma exists_signedSum_eq_absSum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ s : Fin n → Bool, signedSum s x = absSum x := by
  refine ⟨fun i => decide (0 ≤ x i), Finset.sum_congr rfl fun i _ => ?_⟩
  by_cases h : 0 ≤ x i
  · simp [signWeight, h, abs_of_nonneg h]
  · simp [signWeight, h, abs_of_neg (lt_of_not_ge h)]

theorem OMA.solution : type_of% @OMA.S_mo_376538.main := by
  classical
  intro n Ω _ P X hX t ht
  have hs (s : Fin n → Bool) : HasGaussianLaw (fun ω => signedSum s (X ω)) P := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      ∑ i : Fin n, signWeight (s i) • PiLp.proj 2 (fun _ : Fin n => ℝ) i
    simpa [L, signedSum, sum_apply] using hX.map_fun L
  have hAbs : Measurable (absSum : EuclideanSpace ℝ (Fin n) → ℝ) := by
    unfold absSum
    exact (continuous_finsetSum _ fun i _ =>
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).abs).measurable
  have he : Measurable (fun x : ℝ => Real.exp (t * x ^ 2)) := by fun_prop
  have hsq (s : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
      signedSum s x ^ 2 ≤ absSum x ^ 2 := by
    rw [← sq_abs (signedSum s x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_signedSum_le s x) 2
  constructor
  · intro h s
    apply (integrable_exp_sq_iff (hs s) t).mp
    refine h.mono' (he.comp_aemeasurable (hs s).aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsq s (X ω)) ht.le)
  · intro h
    have hsum : Integrable
        (fun ω => ∑ s : Fin n → Bool, Real.exp (t * signedSum s (X ω) ^ 2)) P :=
      integrable_finsetSum _ fun s _ => (integrable_exp_sq_iff (hs s) t).mpr (h s)
    have hm := he.comp_aemeasurable (hAbs.comp_aemeasurable hX.aemeasurable)
    refine hsum.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    obtain ⟨s, hs⟩ := exists_signedSum_eq_absSum (X ω)
    rw [← hs]
    exact Finset.single_le_sum (f := fun s => Real.exp (t * signedSum s (X ω) ^ 2))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ s)
