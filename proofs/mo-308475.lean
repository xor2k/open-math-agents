import OMAStatements.S_mo_308475
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_308475.main := by
  have h : ((volume : MeasureTheory.Measure ℝ).prod (volume : MeasureTheory.Measure ℝ)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = ⊤ := by
    rw [MeasureTheory.Measure.prod_prod]; simp
  refine ⟨h, ?_⟩
  intro c hc
  rw [h]; simp [hc]
