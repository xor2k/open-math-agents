import OMAStatements.S_mo_457718
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory
open scoped Interval

namespace WaveIntegralProof

private theorem real_bounds (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Icc a b, 0 ≤ φ t)
    (hP : 0 < ∫ t in a..b, φ t) :
    (∀ lam : ℝ, 0 ≤ lam →
      Real.exp (a * Real.sqrt lam) * ∫ t in a..b, φ t ≤
        ∫ t in a..b, Real.exp (t * Real.sqrt lam) * φ t) ∧
    (∀ M : ℝ, ∃ lam : ℝ, 0 ≤ lam ∧
      M < ∫ t in a..b, Real.exp (t * Real.sqrt lam) * φ t) := by
  have lower (lam : ℝ) :
      Real.exp (a * Real.sqrt lam) * ∫ t in a..b, φ t ≤
        ∫ t in a..b, Real.exp (t * Real.sqrt lam) * φ t := by
    rw [← intervalIntegral.integral_const_mul]
    have hi (g : ℝ → ℝ) (hg : Continuous g) :
        IntervalIntegrable (fun t => g t * φ t) volume a b :=
      ((hg.continuousOn.mul hφ).mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
    apply intervalIntegral.integral_mono_on hab.le (hi _ continuous_const)
      (hi _ (Real.continuous_exp.comp (continuous_id.mul continuous_const)))
    intro t ht
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.1 (Real.sqrt_nonneg _)))
      (hpos t ht)
  refine ⟨fun lam _ => lower lam, ?_⟩
  intro M
  let P := ∫ t in a..b, φ t
  change 0 < P at hP
  let x := max 0 (M / P) / a
  have hx : 0 ≤ x := div_nonneg (le_max_left _ _) ha.le
  have hax : a * x = max 0 (M / P) := by
    rw [mul_comm, show x = max 0 (M / P) / a from rfl, div_mul_cancel₀ _ ha.ne']
  refine ⟨x ^ 2, sq_nonneg _, lt_of_lt_of_le ?_ (lower _)⟩
  rw [Real.sqrt_sq hx]
  apply (div_lt_iff₀ hP).mp
  rw [hax]
  exact lt_of_lt_of_le
    (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)) (Real.add_one_le_exp _)

private theorem decay {a b : ℝ} (hab : a < b) (m : ℕ) (φ : ℝ → ℂ)
    (hd : ∀ r : ℕ, r < m → ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (deriv^[r] φ) t)
    (hc : ∀ r : ℕ, r ≤ m → ContinuousOn (deriv^[r] φ) (Set.Icc a b))
    (hz : ∀ r : ℕ, r < m → deriv^[r] φ a = 0 ∧ deriv^[r] φ b = 0)
    (ω : ℝ) (hω : 0 < ω) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * φ t‖ ≤
      ω⁻¹ ^ m * ∫ t in a..b, ‖deriv^[m] φ t‖ := by
  let z : ℂ := Complex.I * (ω : ℂ)
  let E (t : ℝ) := Complex.exp (z * (t : ℂ))
  let J (r : ℕ) := ∫ t in a..b, E t * deriv^[r] φ t
  have hE (t : ℝ) : HasDerivAt E (z * E t) t := by
    have H := ((hasDerivAt_id (t : ℂ)).const_mul z).cexp
    simpa [E, mul_comm] using H.comp_ofReal
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun t => (hE t).continuousAt
  have hnorm (t : ℝ) : ‖E t‖ = 1 := by
    simpa only [E, z, mul_assoc, Complex.ofReal_mul] using
      Complex.norm_exp_I_mul_ofReal (ω * t)
  have hstep (r : ℕ) (hr : r < m) : ‖J r‖ = ω⁻¹ * ‖J (r + 1)‖ := by
    have hf (t : ℝ) (ht : t ∈ Set.uIcc a b) :
        HasDerivAt (deriv^[r] φ) (deriv^[r + 1] φ t) t := by
      rw [Function.iterate_succ_apply']
      exact (hd r hr t (by simpa only [Set.uIcc_of_le hab.le] using ht)).hasDerivAt
    have hc' (n : ℕ) (hn : n ≤ m) : ContinuousOn (deriv^[n] φ) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      exact hc n hn
    have H := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      hEc.continuousOn (hc' r hr.le) (fun t _ => hE t)
      (fun t ht => hf t ⟨ht.1.le, ht.2.le⟩)
      ((continuous_const.mul hEc).continuousOn.intervalIntegrable)
      ((hc' (r + 1) (Nat.succ_le_of_lt hr)).intervalIntegrable)
    have h₁ : IntervalIntegrable (fun t => (z * E t) * deriv^[r] φ t) volume a b :=
      (((continuous_const.mul hEc).continuousOn).mul (hc' r hr.le)).intervalIntegrable
    have h₂ : IntervalIntegrable (fun t => E t * deriv^[r + 1] φ t) volume a b :=
      (hEc.continuousOn.mul (hc' (r + 1) (Nat.succ_le_of_lt hr))).intervalIntegrable
    rw [intervalIntegral.integral_add h₁ h₂, (hz r hr).1, (hz r hr).2,
      mul_zero, mul_zero, sub_self] at H
    have heq : z * J r = - J (r + 1) := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [J, ← intervalIntegral.integral_const_mul, mul_assoc] using H
    have Hnorm : ω * ‖J r‖ = ‖J (r + 1)‖ := by
      simpa only [norm_mul, norm_neg, z, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hω] using congrArg norm heq
    have hdiv : ‖J r‖ = ‖J (r + 1)‖ / ω :=
      (eq_div_iff hω.ne').2 (by simpa only [mul_comm] using Hnorm)
    simpa only [div_eq_mul_inv, mul_comm] using hdiv
  have hiter (r : ℕ) (hr : r ≤ m) : ‖J 0‖ = ω⁻¹ ^ r * ‖J r‖ := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [ih (Nat.le_of_succ_le hr), hstep r (Nat.lt_of_succ_le hr), pow_succ, mul_assoc]
  change ‖J 0‖ ≤ _
  rw [hiter m le_rfl]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ‖J m‖ ≤ ∫ t in a..b, ‖E t * deriv^[m] φ t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab.le
    _ = ∫ t in a..b, ‖deriv^[m] φ t‖ := by simp only [norm_mul, hnorm, one_mul]

end WaveIntegralProof

theorem OMA.solution : type_of% @OMA.S_mo_457718.main := by
  constructor
  · exact WaveIntegralProof.real_bounds
  intro a b hab m φ hd hc hz
  have hdecay := WaveIntegralProof.decay hab m φ hd hc hz
  refine ⟨hdecay, ?_⟩
  intro d c ω hm hcp hw
  let A := ∫ t in a..b, ‖deriv^[m] φ t‖
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hab.le fun t => norm_nonneg _
  have hs : Summable (fun k : ℕ => (c⁻¹ ^ 2 * A) * ((k : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left _
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_nat_add_iff 1).mpr hs)
  intro k
  have hk : 1 ≤ k + 1 := by omega
  obtain ⟨hω, hW⟩ := hw (k + 1) hk
  have hInv : ((ω (k + 1)) ^ d)⁻¹ ≤ (c * ((k + 1 : ℕ) : ℝ))⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr hW
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ((ω (k + 1)) ^ d)⁻¹) hInv 2
  calc
    _ ≤ (ω (k + 1))⁻¹ ^ m * A := hdecay _ hω
    _ = (((ω (k + 1)) ^ d)⁻¹) ^ 2 * A := by rw [hm, mul_comm 2 d, pow_mul, inv_pow]
    _ ≤ ((c * ((k + 1 : ℕ) : ℝ))⁻¹) ^ 2 * A :=
      mul_le_mul_of_nonneg_right hsq hA
    _ = _ := by
      simp only [mul_inv_rev, mul_pow, inv_pow]
      ring
