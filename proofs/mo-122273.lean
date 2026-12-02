import OMAStatements.S_mo_122273
import Mathlib

namespace H122273
open MeasureTheory

def T0 : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

noncomputable def L (P₁ P₂ : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight P₁ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight P₂

lemma Lap (P₁ P₂ p : ℝ × ℝ) : L P₁ P₂ p = p.1 • P₁ + p.2 • P₂ := by
  simp [L]

lemma det_L (P₁ P₂ : ℝ × ℝ) :
    LinearMap.det (L P₁ P₂ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = P₁.1 * P₂.2 - P₁.2 * P₂.1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Lap]
  ring

lemma image_L (P₁ P₂ : ℝ × ℝ) : L P₁ P₂ '' T0 = OMA.S_mo_122273.triangle P₁ P₂ := by
  ext x
  simp only [Set.mem_image, T0, Set.mem_ofPred_eq, OMA.S_mo_122273.triangle, Lap]
  constructor
  · rintro ⟨⟨s, t⟩, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨s, t, h1, h2, h3, rfl⟩
  · rintro ⟨s, t, h1, h2, h3, rfl⟩
    exact ⟨⟨s, t⟩, ⟨h1, h2, h3⟩, rfl⟩

lemma T0_meas : MeasurableSet T0 := by
  unfold T0
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

lemma poly_deriv (c0 c1 c2 c3 x : ℝ) :
    HasDerivAt (fun x => c0 * x + c1 * x ^ 2 / 2 + c2 * x ^ 3 / 3 + c3 * x ^ 4 / 4)
      (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) x := by
  have h1 := (hasDerivAt_id x).const_mul c0
  have h2 := ((hasDerivAt_pow 2 x).const_mul c1).div_const 2
  have h3 := ((hasDerivAt_pow 3 x).const_mul c2).div_const 3
  have h4 := ((hasDerivAt_pow 4 x).const_mul c3).div_const 4
  have h := ((h1.add h2).add h3).add h4
  refine HasDerivAt.congr_deriv (f := fun x => c0 * x + c1 * x ^ 2 / 2 + c2 * x ^ 3 / 3 + c3 * x ^ 4 / 4) h ?_
  norm_num; ring

lemma poly_int (a b c0 c1 c2 c3 : ℝ) :
    ∫ x in a..b, (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) =
      (c0 * b + c1 * b ^ 2 / 2 + c2 * b ^ 3 / 3 + c3 * b ^ 4 / 4) -
      (c0 * a + c1 * a ^ 2 / 2 + c2 * a ^ 3 / 3 + c3 * a ^ 4 / 4) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => poly_deriv c0 c1 c2 c3 x)]
  exact (by fun_prop : Continuous fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3).intervalIntegrable _ _

lemma T0_compact : IsCompact T0 := by
  apply Metric.isCompact_of_isClosed_isBounded
  · unfold T0
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · apply (Metric.isBounded_Icc ((0 : ℝ × ℝ)) (1, 1)).subset
    rintro ⟨s, t⟩ ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, ⟨by simp; linarith, by simp; linarith⟩⟩

lemma T0_int (A B C : ℝ) :
    ∫ p in T0, (A * p.1 ^ 2 + B * (p.1 * p.2) + C * p.2 ^ 2) = A / 12 + B / 24 + C / 12 := by
  set f : ℝ × ℝ → ℝ := fun p => A * p.1 ^ 2 + B * (p.1 * p.2) + C * p.2 ^ 2 with hf
  have hfc : Continuous f := by fun_prop
  have hint : Integrable (T0.indicator f) (volume.prod volume) := by
    rw [integrable_indicator_iff T0_meas]
    exact hfc.continuousOn.integrableOn_compact T0_compact
  rw [← integral_indicator T0_meas, Measure.volume_eq_prod, integral_prod _ hint]
  have inner : ∀ s : ℝ, ∫ t, T0.indicator f (s, t) =
      (Set.Icc (0 : ℝ) 1).indicator (fun s => A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 / 2 + C * (1 - s) ^ 3 / 3) s := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have : ∀ t, T0.indicator f (s, t) = (Set.Icc (0 : ℝ) (1 - s)).indicator (fun t => f (s, t)) t := by
        intro t
        by_cases ht : t ∈ Set.Icc (0 : ℝ) (1 - s)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem]
          exact ⟨hs.1, ht.1, by linarith [ht.2]⟩
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem]
          rintro ⟨_, h2, h3⟩
          exact ht ⟨h2, by linarith⟩
      simp_rw [this]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hs.2])]
      have e : ∀ t, f (s, t) = A * s ^ 2 + B * s * t + C * t ^ 2 + 0 * t ^ 3 := by
        intro t; simp only [hf]; ring
      simp_rw [e]
      rw [poly_int]; ring
    · rw [Set.indicator_of_notMem hs]
      have : ∀ t, T0.indicator f (s, t) = 0 := by
        intro t
        apply Set.indicator_of_notMem
        rintro ⟨h1, h2, h3⟩
        exact hs ⟨h1, by linarith⟩
      simp [this]
  simp_rw [inner]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have e : ∀ s : ℝ, A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 / 2 + C * (1 - s) ^ 3 / 3 =
      C / 3 + (B / 2 - C) * s + (A - B + C) * s ^ 2 + (-A + B / 2 - C / 3) * s ^ 3 := by
    intro s; ring
  simp_rw [e]
  rw [poly_int]; ring

end H122273

open MeasureTheory H122273 in
theorem OMA.solution : type_of% @OMA.S_mo_122273.main := by
  intro P₁ P₂
  rcases eq_or_ne (P₁.1 * P₂.2 - P₁.2 * P₂.1) 0 with hD | hD
  · have h0 : volume (OMA.S_mo_122273.triangle P₁ P₂) = 0 := by
      rw [← image_L]
      have := MeasureTheory.Measure.addHaar_image_linearMap (volume : Measure (ℝ × ℝ))
        (L P₁ P₂ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) T0
      rw [det_L, hD] at this
      simpa using this
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, hD]
    simp
  · have hinj : Set.InjOn (L P₁ P₂) T0 := by
      intro p _ q _ h
      rw [Lap, Lap, Prod.ext_iff] at h
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add] at h
      obtain ⟨h1, h2⟩ := h
      have e1 : (p.1 - q.1) * (P₁.1 * P₂.2 - P₁.2 * P₂.1) = 0 := by linear_combination P₂.2 * h1 - P₂.1 * h2
      have e2 : (p.2 - q.2) * (P₁.1 * P₂.2 - P₁.2 * P₂.1) = 0 := by linear_combination P₁.1 * h2 - P₁.2 * h1
      have := (mul_eq_zero.1 e1).resolve_right hD
      have := (mul_eq_zero.1 e2).resolve_right hD
      exact Prod.ext (by linarith) (by linarith)
    rw [← image_L, integral_image_eq_integral_abs_det_fderiv_smul volume T0_meas
      (fun x _ => (L P₁ P₂).hasFDerivAt.hasFDerivWithinAt) hinj]
    simp only [ContinuousLinearMap.det, det_L, smul_eq_mul, Lap, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add]
    have : ∀ p : ℝ × ℝ, |P₁.1 * P₂.2 - P₁.2 * P₂.1| * ((p.1 * P₁.1 + p.2 * P₂.1) ^ 2 + (p.1 * P₁.2 + p.2 * P₂.2) ^ 2)
        = (|P₁.1 * P₂.2 - P₁.2 * P₂.1| * (P₁.1 ^ 2 + P₁.2 ^ 2)) * p.1 ^ 2
          + (|P₁.1 * P₂.2 - P₁.2 * P₂.1| * (2 * (P₁.1 * P₂.1 + P₁.2 * P₂.2))) * (p.1 * p.2)
          + (|P₁.1 * P₂.2 - P₁.2 * P₂.1| * (P₂.1 ^ 2 + P₂.2 ^ 2)) * p.2 ^ 2 := by
      intro p; ring
    simp only [this, T0_int]
    ring
