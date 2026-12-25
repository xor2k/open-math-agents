import OMAStatements.S_mo_5137

open OMA.S_mo_5137

namespace OMA.S_mo_5137

private lemma cauchy_schwarz_sq {M : Type*} [MeasurableSpace M]
    (μ : MeasureTheory.Measure M) [MeasureTheory.IsFiniteMeasure μ]
    (f : M → ℝ) (hf : MeasureTheory.Integrable f μ)
    (hf2 : MeasureTheory.Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, f x ^ 2 ∂μ := by
  set V := μ.real Set.univ with hV
  have hV_nn : 0 ≤ V := MeasureTheory.measureReal_nonneg
  by_cases hV0 : V = 0
  · have hμ0 : μ Set.univ = 0 := by
      have : (μ Set.univ).toReal = 0 := by simpa [hV, MeasureTheory.measureReal_def] using hV0
      exact (ENNReal.toReal_eq_zero_iff (μ Set.univ)).mp this |>.resolve_right
        (MeasureTheory.measure_ne_top μ Set.univ)
    have hμ : μ = 0 := MeasureTheory.Measure.measure_univ_eq_zero.mp hμ0
    simp [hμ, hV0]
  · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    set c := (∫ x, f x ∂μ) / V with hc
    have h_int : MeasureTheory.Integrable (fun x => (f x - c) ^ 2) μ := by
      have h1 : (fun x => (f x - c) ^ 2) = fun x => f x ^ 2 - 2 * c * f x + c ^ 2 := by
        ext x; ring
      have h1 : (fun x => (f x - c) ^ 2) = fun x => f x ^ 2 - 2 * c * f x + c ^ 2 := by
        ext x; ring
      rw [h1]
      exact (hf2.sub (hf.const_mul (2 * c))).add (MeasureTheory.integrable_const (c ^ 2))
    have h_nn : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ :=
      MeasureTheory.integral_nonneg (fun x => sq_nonneg (f x - c))
    have h_exp : ∫ x, (f x - c) ^ 2 ∂μ =
        ∫ x, f x ^ 2 ∂μ - 2 * c * ∫ x, f x ∂μ + c ^ 2 * V := by
      have hsub_int : MeasureTheory.Integrable (fun x => f x ^ 2 - 2 * c * f x) μ :=
        hf2.sub (hf.const_mul (2 * c))
      have hconst_int : MeasureTheory.Integrable (fun _ : M => c ^ 2) μ :=
        MeasureTheory.integrable_const (c ^ 2)
      have h1 : (fun x => (f x - c) ^ 2) = fun x => f x ^ 2 - 2 * c * f x + c ^ 2 := by
        ext x; ring
      rw [h1]
      have ha1 := MeasureTheory.integral_add hsub_int hconst_int
      have ha2 := MeasureTheory.integral_sub hf2 (hf.const_mul (2 * c))
      have ha3 : ∫ x, 2 * c * f x ∂μ = 2 * c * ∫ x, f x ∂μ :=
        MeasureTheory.integral_const_mul (2 * c) f
      have ha4 : ∫ _ : M, c ^ 2 ∂μ = c ^ 2 * V := by
        rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
      linarith
    rw [h_exp, hc] at h_nn
    have hmul := mul_le_mul_of_nonneg_left h_nn hV_nn
    field_simp [hV_pos.ne'] at hmul
    nlinarith

private lemma denom_pos {s0 t : ℝ} (hs0 : s0 < 0) (ht : 0 ≤ t) :
    0 < 1 - (2 / 3 : ℝ) * s0 * t := by
  nlinarith

end OMA.S_mo_5137

theorem OMA.solution : type_of% @OMA.S_mo_5137.main := by
  constructor
  · intro M _ μ _ s gradSq psiSq s0 hgrad hpsi hspsi hpsi2 hgrad_nn hpsi_nn hs_ge hweitz
    have hgrad_int_nn : 0 ≤ ∫ x, gradSq x ∂μ := MeasureTheory.integral_nonneg hgrad_nn
    have hpsi_int_nn : 0 ≤ ∫ x, psiSq x ∂μ := MeasureTheory.integral_nonneg hpsi_nn
    have hpsi2_int_nn : 0 ≤ ∫ x, psiSq x ^ 2 ∂μ :=
      MeasureTheory.integral_nonneg (fun x => sq_nonneg (psiSq x))
    have hs_lower : s0 * ∫ x, psiSq x ∂μ ≤ ∫ x, s x * psiSq x ∂μ := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono (hpsi.const_mul s0) hspsi
        (fun x => mul_le_mul_of_nonneg_right (hs_ge x) (hpsi_nn x))
    have hmain_ineq : ∫ x, gradSq x ∂μ + (1 / 4 : ℝ) * (s0 * ∫ x, psiSq x ∂μ) +
        (1 / 4 : ℝ) * ∫ x, psiSq x ^ 2 ∂μ ≤ 0 := by linarith
    constructor
    · intro hs0_nn
      have hterm_nn : 0 ≤ s0 * ∫ x, psiSq x ∂μ := mul_nonneg hs0_nn hpsi_int_nn
      exact ⟨by linarith, by linarith⟩
    · intro hs0_neg
      have hbound1 : ∫ x, psiSq x ^ 2 ∂μ ≤ (-s0) * ∫ x, psiSq x ∂μ := by linarith
      have hcs := OMA.S_mo_5137.cauchy_schwarz_sq μ psiSq hpsi hpsi2
      have hbound2 : ∫ x, psiSq x ^ 2 ∂μ ≤ s0 ^ 2 * μ.real Set.univ := by
        have hsq : (∫ x, psiSq x ^ 2 ∂μ) ^ 2 ≤
            s0 ^ 2 * (μ.real Set.univ * ∫ x, psiSq x ^ 2 ∂μ) := by
          calc (∫ x, psiSq x ^ 2 ∂μ) ^ 2
              ≤ ((-s0) * ∫ x, psiSq x ∂μ) ^ 2 :=
                pow_le_pow_left₀ hpsi2_int_nn hbound1 2
            _ = s0 ^ 2 * (∫ x, psiSq x ∂μ) ^ 2 := by ring
            _ ≤ s0 ^ 2 * (μ.real Set.univ * ∫ x, psiSq x ^ 2 ∂μ) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg s0)
        by_cases h0 : ∫ x, psiSq x ^ 2 ∂μ = 0
        · rw [h0]
          exact mul_nonneg (sq_nonneg s0) MeasureTheory.measureReal_nonneg
        · have hpos : 0 < ∫ x, psiSq x ^ 2 ∂μ := lt_of_le_of_ne hpsi2_int_nn (Ne.symm h0)
          nlinarith
      have hbound3 : ∫ x, gradSq x ∂μ ≤ (s0 ^ 2 / 4) * μ.real Set.univ := by
        have hquad : ∀ A B : ℝ, (1 / 4 : ℝ) * (s0 * A) + (1 / 4 : ℝ) * B ≤ -∫ x, gradSq x ∂μ →
            A ^ 2 ≤ μ.real Set.univ * B →
            ∫ x, gradSq x ∂μ ≤ (s0 ^ 2 / 4) * μ.real Set.univ := by
          intro A B hAB hAB_cs
          by_cases hV0 : μ.real Set.univ = 0
          · have hμ0 : μ Set.univ = 0 := by
              have : (μ Set.univ).toReal = 0 := by
                simpa [MeasureTheory.measureReal_def] using hV0
              exact (ENNReal.toReal_eq_zero_iff (μ Set.univ)).mp this |>.resolve_right
                (MeasureTheory.measure_ne_top μ Set.univ)
            have hμ : μ = 0 := MeasureTheory.Measure.measure_univ_eq_zero.mp hμ0
            simp [hμ]
          · have hVpos : 0 < μ.real Set.univ :=
              lt_of_le_of_ne MeasureTheory.measureReal_nonneg (Ne.symm hV0)
            have hB : A ^ 2 / μ.real Set.univ ≤ B := (div_le_iff₀ hVpos).mpr (by linarith)
            have hcomp : 0 ≤ (A / μ.real Set.univ + s0 / 2) ^ 2 := sq_nonneg _
            have hmin : -(s0 ^ 2 / 4) * μ.real Set.univ ≤
                (1 / 4 : ℝ) * (s0 * A) + (1 / 4 : ℝ) * (A ^ 2 / μ.real Set.univ) := by
              have := mul_nonneg hVpos.le hcomp
              field_simp [hVpos.ne'] at this ⊢
              nlinarith
            linarith
        exact hquad (∫ x, psiSq x ∂μ) (∫ x, psiSq x ^ 2 ∂μ) (by linarith) hcs
      exact ⟨hbound1, hbound2, hbound3⟩
  · intro s0 hs0
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_5137.ricciBarrier]
    · intro t ht
      have hd_pos : 0 < 1 - (2 / 3 : ℝ) * s0 * t := OMA.S_mo_5137.denom_pos hs0 ht
      refine ⟨div_neg_of_neg_of_pos hs0 hd_pos, ?_⟩
      have hd_deriv : HasDerivAt (fun x : ℝ => 1 - (2 / 3 : ℝ) * s0 * x) (-(2 / 3 : ℝ) * s0) t := by
        have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
        have h2 : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * s0 * x) ((2 / 3 : ℝ) * s0 * 1) t :=
          (hasDerivAt_id t).const_mul ((2 / 3 : ℝ) * s0)
        exact (h1.sub h2).congr_deriv (by ring)
      have hdiv := (hasDerivAt_const t s0).div hd_deriv hd_pos.ne'
      have hder_eq : (0 * (1 - (2 / 3 : ℝ) * s0 * t) - s0 * (-(2 / 3 : ℝ) * s0)) /
          (1 - (2 / 3 : ℝ) * s0 * t) ^ 2 = (2 / 3 : ℝ) * (ricciBarrier s0 t) ^ 2 := by
        simp only [OMA.S_mo_5137.ricciBarrier]
        field_simp [hd_pos.ne']
        ring
      exact hdiv.congr_deriv hder_eq
    · intro t1 ht1 t2 ht2 hlt
      have ht1' : 0 ≤ t1 := ht1
      have ht2' : 0 ≤ t2 := ht2
      have hd1 : 0 < 1 - (2 / 3 : ℝ) * s0 * t1 := OMA.S_mo_5137.denom_pos hs0 ht1'
      have hd2 : 0 < 1 - (2 / 3 : ℝ) * s0 * t2 := OMA.S_mo_5137.denom_pos hs0 ht2'
      have hdl : 1 - (2 / 3 : ℝ) * s0 * t1 < 1 - (2 / 3 : ℝ) * s0 * t2 := by nlinarith
      simp only [OMA.S_mo_5137.ricciBarrier]
      rw [div_lt_div_iff₀ hd1 hd2]
      nlinarith
    · intro t1 ht1 t2 ht2 hlt
      have ht1' : 0 ≤ t1 := ht1
      have ht2' : 0 ≤ t2 := ht2
      have hd1 : 0 < 1 - (2 / 3 : ℝ) * s0 * t1 := OMA.S_mo_5137.denom_pos hs0 ht1'
      have hd2 : 0 < 1 - (2 / 3 : ℝ) * s0 * t2 := OMA.S_mo_5137.denom_pos hs0 ht2'
      have hdl : 1 - (2 / 3 : ℝ) * s0 * t1 < 1 - (2 / 3 : ℝ) * s0 * t2 := by nlinarith
      have h1_neg : ricciBarrier s0 t1 < 0 := div_neg_of_neg_of_pos hs0 hd1
      have h2_neg : ricciBarrier s0 t2 < 0 := div_neg_of_neg_of_pos hs0 hd2
      have hlt_val : ricciBarrier s0 t1 < ricciBarrier s0 t2 := by
        simp only [OMA.S_mo_5137.ricciBarrier]
        rw [div_lt_div_iff₀ hd1 hd2]
        nlinarith
      nlinarith
