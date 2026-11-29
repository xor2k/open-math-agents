import OMAStatements.S_mo_416863
import Mathlib

namespace OMA.P_mo_416863

open scoped Distributions
open MeasureTheory Set

/-- Fubini: the distribution function `t ↦ μ (-∞, t]` has distributional derivative `μ`. -/
lemma keyA (μ : Measure ℝ) [IsFiniteMeasure μ] (φ : ℝ → ℝ) (h1 : ContDiff ℝ 1 φ)
    (h2 : HasCompactSupport φ) :
    ∫ t, deriv φ t * μ.real (Iic t) = - ∫ s, φ s ∂μ := by
  have hc : Continuous (deriv φ) := h1.continuous_deriv le_rfl
  have hd : Integrable (deriv φ) := hc.integrable_of_hasCompactSupport h2.deriv
  have e : ∀ t, deriv φ t * μ.real (Iic t)
      = ∫ s, (Iic t).indicator (fun _ => deriv φ t) s ∂μ := by
    intro t
    rw [integral_indicator_const _ measurableSet_Iic]
    simp [smul_eq_mul, mul_comm]
  have hint : Integrable (Function.uncurry fun t s => (Iic t).indicator (fun _ => deriv φ t) s)
      ((volume : Measure ℝ).prod μ) := by
    have hfun : (Function.uncurry fun t s => (Iic t).indicator (fun _ => deriv φ t) s)
        = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => deriv φ p.1) := by
      funext p
      obtain ⟨t, s⟩ := p
      simp [indicator, Function.uncurry]
    rw [hfun]
    refine (hd.norm.comp_fst μ).mono' ?_ ?_
    · exact ((hc.measurable.comp measurable_fst).indicator
        (measurableSet_le measurable_snd measurable_fst)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => ?_
      by_cases hp : p ∈ {p : ℝ × ℝ | p.2 ≤ p.1}
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
  simp_rw [e]
  rw [integral_integral_swap hint, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  have e2 : (fun t => (Iic t).indicator (fun _ => deriv φ t) s)
      = (Ici s).indicator (deriv φ) := by
    funext t
    simp [indicator]
  simp only [e2]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    h2.integral_Ioi_deriv_eq h1]

/-- A compactly supported smooth function of integral zero is the derivative of a
compactly supported smooth function. -/
lemma keyB (φ : ℝ → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) φ) (h2 : HasCompactSupport φ)
    (h0 : ∫ t, φ t = 0) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ HasCompactSupport Φ ∧ deriv Φ = φ := by
  obtain ⟨R, hR⟩ := h2.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = |R| + 1 := ⟨_, rfl⟩
  have hz : ∀ x, r ≤ |x| → φ x = 0 := by
    intro x hx
    by_contra hne
    have hx' : x ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx'
    linarith [le_abs_self R]
  have hcont : Continuous φ := h1.continuous
  have hrpos : 0 < r := by rw [hr]; positivity
  have hderiv : ∀ x, HasDerivAt (fun x => ∫ t in (-r)..x, φ t) (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hd : deriv (fun x => ∫ t in (-r)..x, φ t) = φ := funext fun x => (hderiv x).deriv
  refine ⟨fun x => ∫ t in (-r)..x, φ t, ?_, ?_, hd⟩
  · rw [contDiff_infty_iff_deriv]
    exact ⟨fun x => (hderiv x).differentiableAt, by rw [hd]; exact h1⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := -r) (b := r)) ?_
    intro x hx
    have htot : ∫ t in (-r)..r, φ t = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith), ← h0]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hz t ?_
      by_contra hlt
      push_neg at hlt
      rw [abs_lt] at hlt
      exact ht ⟨hlt.1, hlt.2.le⟩
    by_cases hxa : x < -r
    · show ∫ t in (-r)..x, φ t = 0
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [uIcc_of_ge hxa.le] at ht
        exact hz t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
    · have hxb : r < x := by
        by_contra hh
        exact hx ⟨by linarith, by linarith⟩
      show ∫ t in (-r)..x, φ t = 0
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ r) (hcont.intervalIntegrable _ _), htot, zero_add,
        intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [uIcc_of_le hxb.le] at ht
        exact hz t (le_trans ht.1 (le_abs_self t))

lemma measG (μ : Measure ℝ) [IsFiniteMeasure μ] : Measurable fun t : ℝ => μ.real (Iic t) :=
  Monotone.measurable fun _ _ hab => measureReal_mono (Iic_subset_Iic.2 hab)

lemma intG (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ) (hg : Integrable g) :
    Integrable fun t => g t * μ.real (Iic t) := by
  refine hg.mul_bdd (c := μ.real univ) (measG μ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

end OMA.P_mo_416863

open scoped Distributions in
open MeasureTheory Set OMA.P_mo_416863 in
theorem OMA.solution : type_of% @OMA.S_mo_416863.main := by
  rintro u ⟨μ, ν, hμ, hν, h⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) :=
    ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, fun _ _ => trivial⟩
  have hψ : ∫ t, ψ t = 1 := b.integral_normed
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => μ.real (Iic t) - ν.real (Iic t) := ⟨_, rfl⟩
  have hFint : ∀ g : ℝ → ℝ, Integrable g → Integrable fun t => g t * F t := by
    intro g hg
    have := (intG μ g hg).sub (intG ν g hg)
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp [hF, mul_sub]
  have hTint : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), Integrable (φ : ℝ → ℝ) := fun φ =>
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have key : ∀ Φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ),
      u (TestFunction.lineDerivCLM ℝ (1 : ℝ) Φ) = ∫ t, deriv Φ t * F t := by
    intro Φ
    have h1 : ContDiff ℝ 1 (Φ : ℝ → ℝ) := Φ.contDiff.of_le (by simp)
    have hc : Continuous (deriv Φ) := h1.continuous_deriv le_rfl
    have hd : Integrable (deriv Φ) := hc.integrable_of_hasCompactSupport Φ.hasCompactSupport.deriv
    have e := h Φ
    rw [Distribution.lineDerivCLM_apply] at e
    have e1 := keyA μ Φ h1 Φ.hasCompactSupport
    have e2 := keyA ν Φ h1 Φ.hasCompactSupport
    have e3 : ∫ t, deriv Φ t * F t
        = (∫ t, deriv Φ t * μ.real (Iic t)) - ∫ t, deriv Φ t * ν.real (Iic t) := by
      rw [← integral_sub (intG μ _ hd) (intG ν _ hd)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp [hF, mul_sub]
    rw [e3, e1, e2]
    linarith
  refine ⟨fun t => F t + (u ψ - ∫ t, ψ t * F t), ?_, ?_⟩
  · have hm : Measurable F := by
      rw [hF]; exact (measG μ).sub (measG ν)
    have hloc : LocallyIntegrable F volume := by
      rw [hF]
      exact (Monotone.locallyIntegrable fun _ _ hab =>
        measureReal_mono (Iic_subset_Iic.2 hab)).sub (Monotone.locallyIntegrable fun _ _ hab =>
        measureReal_mono (Iic_subset_Iic.2 hab))
    exact hloc.add (locallyIntegrable_const _)
  · intro φ
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ t, φ t := ⟨_, rfl⟩
    have h0 : ∫ t, (φ - c • ψ) t = 0 := by
      have : ∀ t, (φ - c • ψ) t = φ t - c * ψ t := fun t => by simp
      simp_rw [this]
      rw [integral_sub (hTint φ) ((hTint ψ).const_mul c), integral_const_mul, hψ, hc]
      ring
    obtain ⟨Φ0, hΦ1, hΦ2, hΦ3⟩ := keyB _ (φ - c • ψ).contDiff (φ - c • ψ).hasCompactSupport h0
    let Φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) := ⟨Φ0, hΦ1, hΦ2, fun _ _ => trivial⟩
    have hΦ : (TestFunction.lineDerivCLM ℝ (1 : ℝ) Φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ))
        = φ - c • ψ := by
      ext x
      rw [TestFunction.lineDerivCLM_apply, if_pos (by simp)]
      show lineDeriv ℝ Φ0 x 1 = _
      rw [← hΦ3]
      exact (hΦ1.differentiable (by simp) x).lineDeriv_eq_fderiv
    have k := key Φ
    rw [hΦ] at k
    have hΦ3' : deriv (Φ : ℝ → ℝ) = (φ - c • ψ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) := hΦ3
    rw [hΦ3', map_sub, map_smul] at k
    have e4 : ∫ t, (φ - c • ψ) t * F t = (∫ t, φ t * F t) - c * ∫ t, ψ t * F t := by
      rw [← integral_const_mul, ← integral_sub (hFint _ (hTint φ))
        ((hFint _ (hTint ψ)).const_mul c)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp
      ring
    have e5 : ∫ t, φ t * (F t + (u ψ - ∫ t, ψ t * F t))
        = (∫ t, φ t * F t) + c * (u ψ - ∫ t, ψ t * F t) := by
      rw [hc, ← integral_mul_const, ← integral_add (hFint _ (hTint φ))
        ((hTint φ).mul_const _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp
      ring
    rw [e5]
    rw [e4, smul_eq_mul] at k
    linarith
