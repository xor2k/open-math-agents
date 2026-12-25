import OMAStatements.S_mo_163963
import Mathlib

open OMA.S_mo_163963

theorem OMA.solution : type_of% @OMA.S_mo_163963.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Dirac delta cannot be represented by a bounded density
    rintro ⟨M, ρ, hM, hbd, heq⟩
    let ε : ℝ := 1 / (2 * (M + 1) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨hint, hval⟩ := heq ε hε
    have hle : (∫ x in (-ε)..ε, ρ x) ≤ ∫ _x in (-ε)..ε, M :=
      intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
        fun x _ => (abs_le.mp (hbd x)).2
    rw [intervalIntegral.integral_const, smul_eq_mul, hval] at hle
    have hsmall : (ε - -ε) * M < 1 := by
      dsimp only [ε]
      rw [show (1 / (2 * (M + 1) + 1) - -(1 / (2 * (M + 1) + 1))) * M =
          (2 * M) / (2 * (M + 1) + 1) by ring, div_lt_one (by linarith)]
      linarith
    linarith
  · -- (2) Translation smearing equals shifted integral and is everywhere differentiable
    intro f a b x hf
    have heq : ∀ y : ℝ, (∫ p in a..b, f (y + p)) = ∫ u in (y + a)..(y + b), f u := fun y => by
      have h := intervalIntegral.integral_comp_add_left f y (a := a) (b := b)
      exact h
    refine ⟨heq x, ?_⟩
    have hfn : (fun y : ℝ => ∫ p in a..b, f (y + p)) = fun y : ℝ => ∫ u in (y + a)..(y + b), f u :=
      funext heq
    rw [hfn]
    have hsplit : (fun y : ℝ => ∫ u in (y + a)..(y + b), f u) =
        fun y : ℝ => (∫ u in (0 : ℝ)..(y + b), f u) - (∫ u in (0 : ℝ)..(y + a), f u) :=
      funext fun y => by
        have := intervalIntegral.integral_add_adjacent_intervals
          (hf.continuousOn.intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := y + a))
          (hf.continuousOn.intervalIntegrable (μ := MeasureTheory.volume) (a := y + a) (b := y + b))
        linarith
    rw [hsplit]
    have hftc : ∀ c : ℝ, HasDerivAt (fun y : ℝ => ∫ u in (0 : ℝ)..(y + c), f u) (f (x + c)) x :=
      fun c => by
        have hF : HasDerivAt (fun z : ℝ => ∫ u in (0 : ℝ)..z, f u) (f (x + c)) (x + c) :=
          intervalIntegral.integral_hasDerivAt_right
            (hf.continuousOn.intervalIntegrable (μ := MeasureTheory.volume))
            (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
        have hin : HasDerivAt (fun y : ℝ => y + c) 1 x := (hasDerivAt_id' x).add_const c
        simpa [Function.comp_def] using hF.comp x hin
    exact (hftc b).fun_sub (hftc a)
  · -- (3) Linearity and positivity of smeared currents
    intro X T a b c α β hab hcα hcβ hadd hsmul
    refine ⟨?_, ?_, fun hnn => ?_⟩
    · have : (fun p : ℝ => T p (fun x => α x + β x)) = fun p : ℝ => T p α + T p β := funext hadd
      rw [this]
      exact intervalIntegral.integral_add
        (hcα.continuousOn.intervalIntegrable (μ := MeasureTheory.volume))
        (hcβ.continuousOn.intervalIntegrable (μ := MeasureTheory.volume))
    · have : (fun p : ℝ => T p (fun x => c * α x)) = fun p : ℝ => c * T p α := funext hsmul
      rw [this, intervalIntegral.integral_const_mul]
    · exact intervalIntegral.integral_nonneg hab fun p _ => hnn p
  · -- (4) Dilation smearing change of variables
    intro f a b x _ hx
    have h := intervalIntegral.integral_comp_mul_right f hx.ne' (a := a) (b := b)
    simpa [smul_eq_mul] using h
