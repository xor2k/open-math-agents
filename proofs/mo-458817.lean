import OMAStatements.S_mo_458817
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  dsimp only
  have hF : ∀ t : ℝ, (∫ _x in Set.Ioo (0:ℝ) 1, if t = 0 then (1:ℝ) else 0) = if t = 0 then 1 else 0 := by
    intro t
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht]
  refine ⟨by simp, ?_⟩
  intro hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (1 / 2) (by norm_num)
  have hx_ne : δ / 2 ≠ 0 := by positivity
  have hx_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hfx := hball hx_dist
  rw [hF (δ / 2), hF 0, if_neg hx_ne, if_pos rfl, Real.dist_eq] at hfx
  norm_num at hfx
