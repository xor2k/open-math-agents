import OMAStatements.S_mo_140702
import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace OMA.S_mo_140702

private def firstDifference (w : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) :=
  {v | v n = false ∧ w n = true ∧ ∀ j < n, v j = w j}

private theorem lexBelow_eq_iUnion (w : ℕ → Bool) :
    lexBelow w = ⋃ n, firstDifference w n := by
  ext v
  simp only [lexBelow, firstDifference, mem_ofPred_eq, mem_iUnion]

private theorem firstDifference_disjoint (w : ℕ → Bool) :
    Pairwise fun m n => Disjoint (firstDifference w m) (firstDifference w n) := by
  intro m n hmn
  rw [Set.disjoint_left]
  intro v hm hn
  change v m = false ∧ w m = true ∧ (∀ j < m, v j = w j) at hm
  change v n = false ∧ w n = true ∧ (∀ j < n, v j = w j) at hn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact Bool.false_ne_true (hm.1.symm.trans ((hn.2.2 m h).trans hm.2.1))
  · exact Bool.false_ne_true (hn.1.symm.trans ((hm.2.2 n h).trans hn.2.1))

private theorem firstDifference_eq_pi (w : ℕ → Bool) (n : ℕ) (hw : w n = true) :
    firstDifference w n = (↑(Finset.range (n + 1)) : Set ℕ).pi
      (fun i => ({if i = n then false else w i} : Set Bool)) := by
  ext v
  simp only [firstDifference, mem_ofPred_eq, mem_pi, Finset.mem_coe, Finset.mem_range,
    mem_singleton_iff, hw, true_and]
  constructor
  · rintro ⟨hn, h⟩ i hi
    by_cases he : i = n
    · simpa [he] using hn
    · simpa [he] using h i (by omega)
  · intro h
    exact ⟨by simpa using h n (by omega), fun i hi => by
      simpa [Nat.ne_of_lt hi] using h i (by omega)⟩

private theorem measurableSet_firstDifference (w : ℕ → Bool) (n : ℕ) :
    MeasurableSet (firstDifference w n) := by
  by_cases hw : w n = true
  · rw [firstDifference_eq_pi w n hw]
    exact MeasurableSet.pi (Finset.finite_toSet _).countable fun _ _ => measurableSet_singleton _
  · simp [firstDifference, hw]

private def prefixPolynomial (m k : ℕ) (p : ℝ) : ℝ :=
  p ^ k * (1 - p) ^ (m - k)

private theorem continuous_prefixPolynomial (m k : ℕ) :
    Continuous (prefixPolynomial m k) := by
  unfold prefixPolynomial
  fun_prop

private noncomputable def prefixTerm (w : ℕ → Bool) (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  if w n = true then ENNReal.ofReal (prefixPolynomial (n + 1) (earlierOnes w n) p) else 0

private theorem bernoulli_singleton {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (b : Bool) :
    bernoulliMeasure true false (projIcc 0 1 zero_le_one p) {b} =
      if b = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
  classical
  rw [projIcc_of_mem _ hp, bernoulliMeasure_apply _ (measurableSet_singleton _)]
  cases b <;> simp [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_symm_eq]

-- adapted from `digitProduct_cylinder` in proofs/mo-252839.lean
private theorem measure_firstDifference (w : ℕ → Bool) (n : ℕ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : biasedDigits p (firstDifference w n) = prefixTerm w n p := by
  by_cases hw : w n = true
  · rw [firstDifference_eq_pi w n hw, biasedDigits,
      Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _), prefixTerm, if_pos hw]
    simp_rw [bernoulli_singleton hp]
    rw [Finset.prod_range_succ, if_pos rfl, if_neg Bool.false_ne_true]
    have hprod :
        (∏ i ∈ Finset.range n, if (if i = n then false else w i) = true then
          ENNReal.ofReal p else ENNReal.ofReal (1 - p)) =
        ∏ i ∈ Finset.range n, if w i = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi))]
    have hcard := (Finset.range n).card_filter_add_card_filter_not (fun i => w i = true)
    rw [Finset.card_range, ← earlierOnes] at hcard
    have hfalse : ((Finset.range n).filter fun i => ¬ w i = true).card = n - earlierOnes w n :=
      by omega
    have hexp : n - earlierOnes w n + 1 = n + 1 - earlierOnes w n := by omega
    rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← earlierOnes, hfalse,
      mul_assoc, ← pow_succ, hexp, prefixPolynomial, ENNReal.ofReal_mul (pow_nonneg hp.1 _),
      ENNReal.ofReal_pow hp.1, ENNReal.ofReal_pow (sub_nonneg.mpr hp.2)]
  · simp [firstDifference, prefixTerm, hw]

private theorem measurable_prefixTerm (w : ℕ → Bool) (n : ℕ) :
    Measurable (prefixTerm w n) := by
  unfold prefixTerm
  by_cases hw : w n = true
  · simp only [hw, if_true]
    exact (continuous_prefixPolynomial _ _).measurable.ennreal_ofReal
  · simp only [hw]
    exact measurable_const

-- adapted from `integral_beta` in proofs/arxiv-2410.17681.lean
private theorem integral_prefixPolynomial (m k : ℕ) (hk : k ≤ m) :
    (∫ p in (0 : ℝ)..1, prefixPolynomial m k p) =
      ((↑(m + 1) : ℝ) * ↑(m.choose k))⁻¹ := by
  have hbeta :
      (↑(∫ p in (0 : ℝ)..1, prefixPolynomial m k p) : ℂ) =
        Complex.betaIntegral ((k : ℂ) + 1) (((m - k : ℕ) : ℂ) + 1) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [Complex.betaIntegral, prefixPolynomial, add_sub_cancel_right,
      Complex.cpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one]
  have hsum : (k : ℂ) + 1 + (((m - k : ℕ) : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) + 1 := by
    exact_mod_cast (show k + 1 + (m - k + 1) = m + 1 + 1 by omega)
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; positivity) (by simp; positivity),
    hsum, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at hbeta
  have hreal : (∫ p in (0 : ℝ)..1, prefixPolynomial m k p) =
      (k.factorial : ℝ) * ((m - k).factorial : ℝ) / ((m + 1).factorial : ℝ) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using hbeta
  have hchoose : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = m.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hpos : 0 < m.choose k := Nat.choose_pos hk
  rw [hreal, Nat.factorial_succ, Nat.cast_mul, ← hchoose]
  field_simp

private theorem lintegral_prefixTerm (w : ℕ → Bool) (n : ℕ) :
    (∫⁻ p in Ioc (0 : ℝ) 1, prefixTerm w n p) =
      if w n = true then
        ((↑(n + 2) : ℝ≥0∞) * ↑((n + 1).choose (earlierOnes w n)))⁻¹ else 0 := by
  by_cases hw : w n = true
  · simp only [prefixTerm, hw, if_true]
    have hk : earlierOnes w n ≤ n + 1 := by
      have h := Finset.card_filter_le (s := Finset.range n) (fun i => w i = true)
      rw [Finset.card_range, ← earlierOnes] at h
      omega
    have hi : IntegrableOn (prefixPolynomial (n + 1) (earlierOnes w n)) (Ioc (0 : ℝ) 1) :=
      ((continuous_prefixPolynomial _ _).intervalIntegrable (μ := volume) 0 1).1
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] prefixPolynomial (n + 1) (earlierOnes w n) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun p hp =>
        mul_nonneg (pow_nonneg hp.1.le _) (pow_nonneg (sub_nonneg.mpr hp.2) _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, ← intervalIntegral.integral_of_le zero_le_one,
      integral_prefixPolynomial _ _ hk]
    have hpos : 0 < ((↑(n + 2) : ℝ) * ↑((n + 1).choose (earlierOnes w n))) :=
      mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos hk)
    rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  · simp [prefixTerm, hw]

end OMA.S_mo_140702

open OMA.S_mo_140702

theorem OMA.solution : type_of% @OMA.S_mo_140702.main := by
  intro w
  have hmeasure (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) 1) :
      biasedDigits p (lexBelow w) = ∑' n, prefixTerm w n p := by
    rw [lexBelow_eq_iUnion, measure_iUnion (firstDifference_disjoint w)
      (measurableSet_firstDifference w)]
    exact tsum_congr fun n => measure_firstDifference w n ⟨hp.1.le, hp.2⟩
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hmeasure),
    lintegral_tsum (fun n => (measurable_prefixTerm w n).aemeasurable)]
  exact tsum_congr fun n => (lintegral_prefixTerm w n).symm
