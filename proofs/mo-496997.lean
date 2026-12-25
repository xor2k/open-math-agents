import OMAStatements.S_mo_496997
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_496997.main := by
  intro C _ _ M _ ev unit hunit hzero hsum hX hg
  obtain ⟨X, hX⟩ := hX
  obtain ⟨g, hg⟩ := hg
  have h := hsum unit g X
  rw [hg, hunit X] at h
  obtain ⟨i, p, hip⟩ := h
  apply hX
  rw [← hip, ← Category.id_comp p, hzero X]
  simp
