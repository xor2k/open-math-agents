import OMAStatements.S_mo_483629
import Mathlib

open OMA.S_mo_483629

theorem OMA.solution : type_of% @OMA.S_mo_483629.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Bessel potential symbol group law
    intro ξ s t
    have hpos : 0 < 1 + ξ ^ 2 := by positivity
    refine ⟨Real.rpow_pos_of_pos hpos _, ?_, ?_, ?_⟩
    · unfold besselSym
      rw [← Real.rpow_add hpos]; congr 1; ring
    · simp [besselSym]
    · unfold besselSym
      rw [show -s / 2 = -(s / 2) by ring, Real.rpow_neg hpos.le]
  · -- (2) Equivalence of <xi>^1 and 1 + |xi|
    intro ξ
    have h1 : besselSym ξ 1 = Real.sqrt (1 + ξ ^ 2) := by
      unfold besselSym; rw [Real.sqrt_eq_rpow]
    rw [h1]
    have hsq : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
    constructor
    · rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 + |ξ|))]
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (1 - |ξ|)]
    · rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + |ξ|)]
      apply Real.sqrt_le_sqrt
      nlinarith [abs_nonneg ξ]
  · -- (3) s = 2 Bessel-Sobolev identity
    intro ξ
    unfold besselSym
    norm_num
    ring
  · -- (4) Hardy H^1 - BMO constant-shift cancellation
    intro a b c f g hab hf hg hzero
    have heq : (fun x => f x * (g x + c)) = fun x => f x * g x + c * f x := by ext x; ring
    have hifg : IntervalIntegrable (fun x => f x * g x) MeasureTheory.volume a b :=
      (hf.mul hg).intervalIntegrable_of_Icc hab
    rw [heq,
        intervalIntegral.integral_add hifg
          ((hf.intervalIntegrable_of_Icc hab).const_mul c),
        intervalIntegral.integral_const_mul, hzero, mul_zero, add_zero]
  · -- (5) L^infty subset BMO oscillation bound <= 2 M
    intro a b M g hab hg hbd
    dsimp only
    set gbar : ℝ := (b - a)⁻¹ * ∫ x in a..b, g x
    have hba : 0 < b - a := sub_pos.mpr hab
    have hMnn : 0 ≤ M := le_trans (abs_nonneg (g a)) (hbd a ⟨le_rfl, hab.le⟩)
    have hgbar_le : |gbar| ≤ M := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hba)]
      have hint : |∫ x in a..b, g x| ≤ (b - a) * M := calc
        |∫ x in a..b, g x| ≤ ∫ x in a..b, |g x| := by
          simpa using intervalIntegral.abs_integral_le_integral_abs hab.le
        _ ≤ ∫ _ in a..b, M :=
          intervalIntegral.integral_mono_on hab.le
            (hg.abs.intervalIntegrable_of_Icc hab.le)
            (intervalIntegrable_const (μ := MeasureTheory.volume)) hbd
        _ = (b - a) * M := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]
      calc (b - a)⁻¹ * |∫ x in a..b, g x|
          ≤ (b - a)⁻¹ * ((b - a) * M) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hba.le)
        _ = M := by field_simp [hba.ne']
    have hpt : ∀ x ∈ Set.Icc a b, |g x - gbar| ≤ 2 * M := fun x hx => calc
      |g x - gbar| ≤ |g x| + |gbar| := abs_sub _ _
      _ ≤ M + M := add_le_add (hbd x hx) hgbar_le
      _ = 2 * M := by ring
    have hint_osc : ∫ x in a..b, |g x - gbar| ≤ (b - a) * (2 * M) := calc
      ∫ x in a..b, |g x - gbar|
          ≤ ∫ _ in a..b, 2 * M :=
            intervalIntegral.integral_mono_on hab.le
              ((hg.sub continuousOn_const).abs.intervalIntegrable_of_Icc hab.le)
              (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
      _ = (b - a) * (2 * M) := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]
    calc (b - a)⁻¹ * ∫ x in a..b, |g x - gbar|
        ≤ (b - a)⁻¹ * ((b - a) * (2 * M)) :=
          mul_le_mul_of_nonneg_left hint_osc (inv_nonneg.mpr hba.le)
      _ = 2 * M := by field_simp [hba.ne']
  · -- (6) Complex interpolation exponent (H^1, BMO)_theta = H^{s, p}
    intro θ hθ0 hθ1
    constructor
    · exact one_lt_inv₀ (by linarith) |>.mpr (by linarith)
    · rintro rfl; norm_num
