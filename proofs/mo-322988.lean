import OMAStatements.S_mo_322988

open MeasureTheory ProbabilityTheory
open OMA.S_mo_322988
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_322988.main := by
  constructor
  · intro Ω _ μ X _ _ hwindow i j k l hlag
    let s : ℤ := (i.val : ℤ) - k.val
    have hk : s + (k.val : ℤ) = i.val := by
      dsimp [s]
      omega
    have hl : s + (l.val : ℤ) = j.val := by
      dsimp [s]
      omega
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M k l) (hwindow s)
    simpa [windowCovariance, hk, hl] using h
  · let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
    have hμ : IsProbabilityMeasure μ := ⟨by
      simp [μ, ← two_mul, ENNReal.mul_inv_cancel]⟩
    let Y : Bool → ℝ := fun b => if b then 1 else -1
    let X : ℤ → Bool → ℝ := fun t => if t = 2 then -Y else Y
    have havg (f : Bool → ℝ) : ∫ b, f b ∂μ = (f false + f true) / 2 := by
      rw [show μ = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) from rfl,
        integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite]
      simp [div_eq_inv_mul]
    have hcov : covariance Y Y μ = 1 := by
      have hmean : ∫ b, Y b ∂μ = 0 := by
        rw [havg]
        norm_num [Y]
      rw [covariance, hmean, havg]
      norm_num [Y]
    have hlaw : μ.map (-Y) = μ.map Y := by
      simp [μ, Measure.map_add _ _ Measurable.of_discrete,
        Measure.map_dirac' Measurable.of_discrete, Y, add_comm]
    refine ⟨Bool, inferInstance, μ, X, 1, hμ, by norm_num, ?_, ?_⟩
    · intro t
      refine ⟨MemLp.of_discrete, ?_, ?_⟩
      · by_cases ht : t = 2 <;>
          simp [X, ht, covariance_neg_left, covariance_neg_right, hcov]
      · by_cases ht : t = 2 <;> norm_num [X, ht, hlaw]
    · intro htoeplitz
      have h := htoeplitz 0 1 1 2 (by decide)
      change covariance (X 0) (X 1) μ = covariance (X 1) (X 2) μ at h
      norm_num [X, covariance_neg_right, hcov] at h
