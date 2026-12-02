import OMAStatements.S_mo_368498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368498.main := by
  refine ⟨by decide, ?_⟩
  intro h
  have := h 3 ![3, 4, 5] ![0, 1, 2] (by decide) (by decide)
  have hd : (OMA.S_mo_368498.inc.submatrix ![3, 4, 5] ![0, 1, 2]).det = -2 := by
    rw [Matrix.det_fin_three]
    simp [OMA.S_mo_368498.inc, OMA.S_mo_368498.edges]
  rw [hd] at this
  obtain ⟨s, hs⟩ := this
  cases s <;> simp at hs <;> omega
