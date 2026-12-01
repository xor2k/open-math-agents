import OMAStatements.S_mo_460606

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The scaled sample fraction is unbiased, and its error is bounded by Chebyshev's inequality
using independence and the variance bound for indicators. -/
theorem OMA.solution : type_of% @OMA.S_mo_460606.main := by
  classical
  intro d k N hN sites W _hW h0 hfin i ν μ estimate
  let C := OMA.S_mo_460606.cell sites i
  have hC : MeasurableSet C := by
    have h : C = ⋂ j : Fin k, {x | dist x (sites i) ≤ dist x (sites j)} := by
      ext x
      simp [C, OMA.S_mo_460606.cell]
    rw [h]
    exact MeasurableSet.iInter fun j =>
      (isClosed_le (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).measurableSet

  let V := volume.real W
  let T := volume.real (W ∩ C)
  have hV : V ≠ 0 := (ENNReal.toReal_pos h0 hfin).ne'
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'

  have : IsProbabilityMeasure ν := ⟨by
    change ((volume W)⁻¹ • volume.restrict W) univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel h0 hfin]⟩
  have : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => ν))
    infer_instance

  let f : EuclideanSpace ℝ (Fin d) → ℝ := C.indicator 1
  have hf : Measurable f := measurable_const.indicator hC
  have hf01 : ∀ᵐ x ∂ν, f x ∈ Icc (0 : ℝ) 1 :=
    ae_of_all _ fun x => by
      by_cases hx : x ∈ C <;> simp [f, hx]
  -- adapted from `binIndicator_memLp` in Erdos653.erdos_653.R2.H2.lean
  have hfLp : MemLp f 2 ν := memLp_of_bounded hf01 hf.aestronglyMeasurable 2
  -- adapted from `radial_moments` in mo-462932.lean
  let X (j : Fin N) (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ := f (x j)
  let S : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := ∑ j, X j
  have hS (x : Fin N → EuclideanSpace ℝ (Fin d)) : S x = ∑ j, X j x :=
    Finset.sum_apply _ _ _
  have hX (j : Fin N) : MemLp (X j) 2 μ :=
    hfLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => ν) j)
  have hSLp : MemLp S 2 μ := memLp_finsetSum' _ (fun j _ => hX j)
  have hEstimate : estimate = fun x => (V / (N : ℝ)) * S x := by
    funext x
    change V * (∑ j, X j x) / (N : ℝ) = _
    rw [hS]
    ring

  have hfMean : (∫ x, f x ∂ν) = V⁻¹ * T := by
    rw [show (∫ x, f x ∂ν) = ν.real C from integral_indicator_one hC]
    change (((volume W)⁻¹ • volume.restrict W) C).toReal = _
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hC,
      ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm C W]
    rfl
  have hXMean (j : Fin N) : (∫ x, X j x ∂μ) = V⁻¹ * T := by
    have h := integral_comp_eval (μ := fun _ : Fin N => ν) (i := j) hf.aestronglyMeasurable
    exact h.trans hfMean
  have hMean : (∫ x, estimate x ∂μ) = T := by
    rw [hEstimate, integral_const_mul]
    simp only [hS]
    rw [integral_finsetSum _ (fun j _ => (hX j).integrable (by norm_num))]
    simp only [hXMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨hMean, ?_⟩
  intro ε hε
  have hVarf : variance f ν ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa only [sub_zero] using variance_le_sq_of_bounded hf01 hf.aemeasurable
  have hVarS : variance S μ = (N : ℝ) * variance f ν := by
    change variance (∑ j : Fin N, fun x => f (x j)) (Measure.pi (fun _ : Fin N => ν)) = _
    rw [variance_sum_pi (μ := fun _ : Fin N => ν) (X := fun _ => f) (fun _ => hfLp)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hVar : variance estimate μ ≤ V ^ 2 / (4 * (N : ℝ)) := by
    rw [hEstimate, variance_const_mul, hVarS]
    calc
      _ ≤ (V / (N : ℝ)) ^ 2 * ((N : ℝ) * (1 / 2 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hVarf (Nat.cast_nonneg N)) (sq_nonneg _)
      _ = _ := by
        field_simp [hNreal]
        ring
  have hEstimateLp : MemLp estimate 2 μ := by
    rw [hEstimate]
    exact hSLp.const_mul (V / (N : ℝ))
  change μ.real {x | ε ≤ |estimate x - T|} ≤ V ^ 2 / (4 * (N : ℝ) * ε ^ 2)
  rw [← hMean]
  calc
    _ ≤ variance estimate μ / ε ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
        (meas_ge_le_variance_div_sq hEstimateLp hε)
    _ ≤ _ := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hVar (sq_nonneg _)
