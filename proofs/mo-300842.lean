import OMAStatements.S_mo_300842
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300842.main := by
  refine ⟨MeasureTheory.Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1), ?_, ?_⟩
  · infer_instance
  · intro I
    exact MeasureTheory.Measure.infinitePi_map_restrict _
