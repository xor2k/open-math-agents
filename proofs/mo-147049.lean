import OMAStatements.S_mo_147049
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_147049.main := by
  intro L _ _ loc _ hdef hidem hnz x hx
  constructor
  · rintro ⟨hx0, hmin⟩
    refine ⟨x, ⟨hx0, fun y hy => ?_⟩, hx, hx0⟩
    by_contra hy0
    exact hnz x y hx hy.le hy0 (hmin (loc y) (hidem y) (lt_of_le_of_lt (hdef y) hy))
  · rintro ⟨a, ha, hax, hx0⟩
    refine ⟨hx0, fun y _ hy => ha.2 y (lt_of_lt_of_le hy ?_)⟩
    rw [← hax]
    exact hdef a
