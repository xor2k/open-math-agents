import OMAStatements.S_mo_424611

open OMA.S_mo_424611
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_424611.main := by
  intro Ω _ μ rate hrate initial arrivals law τ hτ hconst
  obtain ⟨s, t, hst⟩ := hτ
  have hevents :
      ({ω | arrivals ω (τ s) = 0} : Set Ω) =ᵐ[μ]
        ({ω | arrivals ω (τ t) = 0} : Set Ω) := by
    filter_upwards [hconst] with ω hω
    have harr := Nat.add_left_cancel (hω s t)
    change (arrivals ω (τ s) = 0) = (arrivals ω (τ t) = 0)
    rw [harr]
  have hmeasure := measure_congr hevents
  rw [law (τ s) 0, law (τ t) 0] at hmeasure
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at hmeasure
  have hexp := congrArg ENNReal.toReal hmeasure
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hexp
  have hneg := Real.exp_injective hexp
  have hmul : rate * (τ s : ℝ) = rate * (τ t : ℝ) := neg_injective hneg
  have hreal : (τ s : ℝ) = (τ t : ℝ) := mul_left_cancel₀ (ne_of_gt hrate) hmul
  exact hst (NNReal.eq hreal)
