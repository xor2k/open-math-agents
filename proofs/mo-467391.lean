import OMAStatements.S_mo_467391
import Mathlib

open OMA.S_mo_467391
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  refine ⟨?_, ?_⟩
  · intro ξ
    refine Eq.trans (integral_congr_ae ?_) (show (∫ _ : ℝ, (0 : ℂ)) = 0 by simp)
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ (measure_singleton (0 : ℝ))
    intro x hx
    rw [Set.mem_singleton_iff]
    by_contra h0
    apply hx
    simp [h0]
  · intro hf
    have ho := IsOpen.preimage hf (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ)))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 (by simp)
    have hpos : 0 < ε / 2 := by linarith
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
      linarith
    have hbad := hball hmem
    have hne : ε / 2 ≠ 0 := ne_of_gt hpos
    revert hbad
    simp [hne]
