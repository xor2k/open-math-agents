import OMAStatements.S_mo_180160

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace OMA.S_mo_180160

/-- The generating function of a binomial law follows from the binomial theorem. -/
private lemma binomial_pgf (N : ℕ) (p : I) (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ k, ENNReal.ofReal (s ^ k) ∂binomial N p) =
      ENNReal.ofReal ((1 - (p : ℝ) + (p : ℝ) * s) ^ N) := by
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  rw [binomial_eq_sum_dirac, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [add_comm (1 - (p : ℝ)) ((p : ℝ) * s), add_pow]
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hp hs) _) (pow_nonneg hq _))
      (Nat.cast_nonneg _))]
  rw [Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← ENNReal.ofReal_mul' (pow_nonneg hs _), mul_pow]
  congr 1
  ring

/-- Conditioning on the current generation composes its generating function with the offspring generating function. -/
private lemma generation_pgf (n : ℕ) (p : I) (μ : ℕ → Measure ℕ)
    (h0 : μ 0 = Measure.dirac 1)
    (hstep : ∀ i, μ (i + 1) = (μ i).bind (fun k => binomial (n * k) p))
    (i : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ k, ENNReal.ofReal (s ^ k) ∂μ i) = ENNReal.ofReal ((offspring n p)^[i] s) := by
  induction i generalizing s with
  | zero => simp [h0, lintegral_dirac]
  | succ i ih =>
    have hK : Measurable (fun k : ℕ => binomial (n * k) p) := Measurable.of_discrete
    have hf : Measurable (fun k : ℕ => ENNReal.ofReal (s ^ k)) := Measurable.of_discrete
    rw [hstep, Measure.lintegral_bind hK.aemeasurable hf.aemeasurable]
    calc
      _ = ∫⁻ k, ENNReal.ofReal ((offspring n p s) ^ k) ∂μ i := by
        refine lintegral_congr fun k => ?_
        rw [binomial_pgf _ _ _ hs, offspring, pow_mul]
      _ = _ := by
        rw [Function.iterate_succ_apply, ih]
        exact pow_nonneg
          (add_nonneg (sub_nonneg.mpr p.2.2) (mul_nonneg p.2.1 hs)) _

end OMA.S_mo_180160

theorem OMA.solution : type_of% @OMA.S_mo_180160.main := by
  intro n p μ h0 hstep i m s hs
  have hs₀ : 0 < s := zero_lt_one.trans hs
  rw [← OMA.S_mo_180160.generation_pgf n p μ h0 hstep i s hs₀.le]
  have hf : Measurable (fun k : ℕ => ENNReal.ofReal (s ^ k)) := Measurable.of_discrete
  calc
    μ i {k | m ≤ k} ≤ μ i {k | ENNReal.ofReal (s ^ m) ≤ ENNReal.ofReal (s ^ k)} :=
      measure_mono fun k hk => ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hs.le hk)
    _ ≤ _ := meas_ge_le_lintegral_div hf.aemeasurable
      (ENNReal.ofReal_pos.mpr (pow_pos hs₀ m)).ne' ENNReal.ofReal_ne_top
