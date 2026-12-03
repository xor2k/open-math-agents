import OMAStatements.S_mo_180160
import Mathlib

namespace OMA.Aux180160
open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval
open OMA.S_mo_180160
lemma binom_lint (N : ℕ) (p : I) (s : ℝ) (hs : 0 ≤ s) :
    ∫⁻ j, ENNReal.ofReal (s ^ j) ∂(binomial N p) = ENNReal.ofReal ((1 - (p:ℝ) + p * s) ^ N) := by
  have hp0 : 0 ≤ (p:ℝ) := p.2.1
  have hp1 : (p:ℝ) ≤ 1 := p.2.2
  rw [binomial_eq_sum_dirac, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  have : (1 - (p:ℝ) + p * s) ^ N = ∑ k ∈ Finset.Iic N, (N.choose k * (p:ℝ) ^ k * (1 - p) ^ (N - k)) * s ^ k := by
    have hI : Finset.Iic N = Finset.range (N+1) := by ext; simp
    rw [hI, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [this, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have : (0:ℝ) ≤ 1 - p := by linarith
    rw [smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  · intro k _
    have : (0:ℝ) ≤ 1 - p := by linarith
    positivity


lemma mainaux :
    ∀ (n : ℕ) (p : I) (μ : ℕ → Measure ℕ),
      μ 0 = Measure.dirac 1 →
      (∀ i, μ (i + 1) = (μ i).bind (fun k => binomial (n * k) p)) →
      ∀ (i m : ℕ) (s : ℝ), 1 < s →
        μ i {k | m ≤ k} ≤ (ENNReal.ofReal ((offspring n p)^[i] s)) /
          ENNReal.ofReal (s^m) := by
  intro n p μ h0 hs
  have key : ∀ i (s : ℝ), 0 ≤ s → ∫⁻ k, ENNReal.ofReal (s ^ k) ∂(μ i) = ENNReal.ofReal ((offspring n p)^[i] s) := by
    intro i
    induction i with
    | zero => intro s hs0; simp [h0]
    | succ i ih =>
      intro s hs0
      rw [hs, Measure.lintegral_bind (Measurable.of_discrete.aemeasurable) (Measurable.of_discrete.aemeasurable)]
      have hF : 0 ≤ offspring n p s := by
        unfold offspring
        have : (0:ℝ) ≤ 1 - p := by have := p.2.2; linarith
        have := p.2.1
        positivity
      simp_rw [binom_lint _ p s hs0]
      have : ∀ k:ℕ, (1 - (p:ℝ) + p * s) ^ (n * k) = (offspring n p s) ^ k := by
        intro k; unfold offspring; rw [mul_comm, pow_mul]
      simp_rw [this]
      rw [ih _ hF, Function.iterate_succ_apply]
  intro i m s hs1
  have hpos : 0 < ENNReal.ofReal (s^m) := ENNReal.ofReal_pos.2 (by positivity)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  rw [← key i s (by linarith)]
  have hmeas : Measurable (fun k : ℕ => ENNReal.ofReal (s ^ k)) := Measurable.of_discrete
  calc ENNReal.ofReal (s ^ m) * μ i {k | m ≤ k}
      ≤ ENNReal.ofReal (s ^ m) * μ i {k | ENNReal.ofReal (s ^ m) ≤ ENNReal.ofReal (s ^ k)} := by
        refine mul_le_mul_right (measure_mono fun k hk => ?_) _
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hs1.le hk)
    _ ≤ _ := mul_meas_ge_le_lintegral hmeas _


end OMA.Aux180160

open OMA.Aux180160 in
theorem OMA.solution : type_of% @OMA.S_mo_180160.main := mainaux
