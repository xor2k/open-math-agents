import OMAStatements.S_mo_334521

open OMA.S_mo_334521
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_334521.main := by
  intro f l
  have htranslate (x : ℝ) : osc f l x = osc f 0 (x + l) := by
    unfold osc
    apply integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro y
    have hphase : y * x + l * y = y * (x + l) + 0 * y := by ring
    simp only [hphase]
  calc
    (∫ x : ℝ, ‖osc f l x‖) = (∫ x : ℝ, ‖osc f 0 (x + l)‖) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => congrArg norm (htranslate x)
    _ = ∫ x : ℝ, ‖osc f 0 x‖ :=
      integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun x : ℝ => ‖osc f 0 x‖) l
