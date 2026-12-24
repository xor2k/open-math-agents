import OMAStatements.S_mo_176860
import Mathlib

open MeasureTheory Set
open scoped ENNReal MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_176860.main := by
  intro D _ _ _ _ ω hfin hω
  have key : ∀ x y : D, dist x y ≤ (μH[1] (univ : Set D)).toReal := by
    intro x y
    have hL : LipschitzWith 1 (fun z : D => dist x z) := LipschitzWith.dist_right x
    have h1 : Icc (0 : ℝ) (dist x y) ⊆ (fun z : D => dist x z) '' univ := by
      have h := (isPreconnected_univ (α := D)).intermediate_value (mem_univ x) (mem_univ y)
        hL.continuous.continuousOn
      simpa using h
    have h2 := hL.hausdorffMeasure_image_le (d := 1) zero_le_one (univ : Set D)
    have h3 : ENNReal.ofReal (dist x y) ≤ μH[1] (univ : Set D) := by
      calc ENNReal.ofReal (dist x y) = volume (Icc (0 : ℝ) (dist x y)) := by simp
        _ = μH[1] (Icc (0 : ℝ) (dist x y)) := by rw [hausdorffMeasure_real]
        _ ≤ μH[1] ((fun z : D => dist x z) '' univ) := measure_mono h1
        _ ≤ μH[1] (univ : Set D) := by simpa using h2
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h3
  refine ⟨fun x y => by have := key x y; linarith, fun h => ⟨fun x y => ?_⟩, fun h => ?_⟩
  · have := key x y
    exact dist_le_zero.1 (by linarith)
  · haveI := Measure.noAtoms_hausdorff D (zero_lt_one : (0 : ℝ) < 1)
    have h0 : μH[1] (univ : Set D) = 0 := subsingleton_univ.measure_zero _
    rw [hω, h0]
    simp
