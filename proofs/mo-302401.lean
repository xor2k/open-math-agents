import OMAStatements.S_mo_302401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302401.main := by
  intro x hx0 hxs
  have key : ∀ s > 0, ∀ y, x 0 ≤ y → 
      OMA.S_mo_302401.betValue s (x s) y = 1 - x s * (1 + s) := by
    intro s hs y hy
    have h1 := (hxs s hs).2
    unfold OMA.S_mo_302401.betValue
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    ring
  refine ⟨?_, ?_⟩
  · constructor
    · intro h s hs
      have := h s hs
      rw [key s hs (x 0) le_rfl] at this
      unfold OMA.S_mo_302401.checkValue at this
      have hp : (0:ℝ) < 1 + s := by linarith
      field_simp
      linarith
    · intro h s hs
      rw [key s hs (x 0) le_rfl]
      unfold OMA.S_mo_302401.checkValue
      have hp : (0:ℝ) < 1 + s := by linarith
      rw [h s hs]
      field_simp
  · intro h y hy s hs
    rw [key s hs y hy.1]
    unfold OMA.S_mo_302401.checkValue
    have hp : (0:ℝ) < 1 + s := by linarith
    rw [h s hs]
    field_simp
    ring
