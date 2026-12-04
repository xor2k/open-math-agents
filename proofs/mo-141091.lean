import OMAStatements.S_mo_141091
open OMA.S_mo_141091
open MeasureTheory
open scoped ComplexConjugate

lemma oma141091_coeff_conj (f : OMA.S_mo_141091.Circle → ℂ) (n : ℤ) :
    fourierCoeff (fun x => conj (f x)) n = conj (fourierCoeff f (-n)) := by
  let L : ℂ ≃L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv
  unfold fourierCoeff
  rw [neg_neg]
  change (∫ x, fourier (-n) x • conj (f x) ∂haar) =
    L (∫ x, fourier n x • f x ∂haar)
  rw [← L.integral_comp_comm]
  apply integral_congr_ae
  filter_upwards [] with x
  change fourier (-n) x * conj (f x) = conj (fourier n x * f x)
  rw [fourier_neg, map_mul]

lemma oma141091_weight_pos (n : ℤ) : 0 < weight n := by
  unfold weight
  positivity

lemma oma141091_norm_le_weight (n : ℤ) : ‖(n : ℂ)‖ ≤ weight n := by
  rw [Complex.norm_intCast]
  unfold weight
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_141091.main := by
  classical
  intro f hf hunit
  have hae : (fun x => (f x)⁻¹) =ᵐ[haar] (fun x => conj (f x)) := by
    filter_upwards [hunit] with x hx
    simp [Complex.inv_def, Complex.normSq_eq_norm_sq, hx]
  have hconj : MemLp (fun x => conj (f x)) 2 haar := by
    apply hf.1.of_le (Complex.conjLIE.continuous.comp_aestronglyMeasurable
      hf.1.aestronglyMeasurable)
    filter_upwards [] with x
    exact (Complex.conjLIE.norm_map (f x)).le
  have hcoeff (n : ℤ) :
      fourierCoeff (fun x => (f x)⁻¹) n = conj (fourierCoeff f (-n)) := by
    rw [← oma141091_coeff_conj]
    unfold fourierCoeff
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
  refine ⟨hae, ⟨MemLp.ae_eq hae.symm hconj, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hs := ((Equiv.neg ℤ).summable_iff).2 hf.2
    simpa [Function.comp_def, weight, hcoeff] using hs
  · filter_upwards [hunit] with x hx
    simp [norm_inv, hx]
  · unfold HminusHalf
    apply Summable.of_nonneg_of_le _ _ hf.2
    · intro n
      exact div_nonneg (sq_nonneg _) (oma141091_weight_pos n).le
    · intro n
      simp only [angularDerivative, norm_mul, Complex.norm_I, one_mul]
      apply (div_le_iff₀ (oma141091_weight_pos n)).2
      calc
        (‖(n : ℂ)‖ * ‖fourierCoeff f n‖) ^ 2 ≤
            (weight n * ‖fourierCoeff f n‖) ^ 2 := by
              gcongr
              exact oma141091_norm_le_weight n
        _ = weight n * ‖fourierCoeff f n‖ ^ 2 * weight n := by ring
  · intro g hg
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (hg.2.add hf.2)
    intro n
    simp only [angularDerivative, norm_mul, Complex.norm_I, one_mul, RCLike.norm_conj]
    calc
      ‖fourierCoeff g n‖ * (‖(n : ℂ)‖ * ‖fourierCoeff f n‖) ≤
          ‖fourierCoeff g n‖ * (weight n * ‖fourierCoeff f n‖) := by
            gcongr
            exact oma141091_norm_le_weight n
      _ = weight n * (‖fourierCoeff g n‖ * ‖fourierCoeff f n‖) := by ring
      _ ≤ weight n * ‖fourierCoeff g n‖ ^ 2 + weight n * ‖fourierCoeff f n‖ ^ 2 := by
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (oma141091_weight_pos n).le
        nlinarith [sq_nonneg (‖fourierCoeff g n‖ - ‖fourierCoeff f n‖),
          sq_nonneg ‖fourierCoeff g n‖, sq_nonneg ‖fourierCoeff f n‖]
  · rw [← tsum_div_const]
    apply tsum_congr
    intro n
    rw [angularDerivative]
    change (conj (fourierCoeff f n) * (Complex.I * (n : ℂ) * fourierCoeff f n)) /
      Complex.I = _
    rw [show conj (fourierCoeff f n) * (Complex.I * (n : ℂ) * fourierCoeff f n) =
      (n : ℂ) * (fourierCoeff f n * conj (fourierCoeff f n)) * Complex.I by ring,
      mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
