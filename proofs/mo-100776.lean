import OMAStatements.S_mo_100776
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_100776.main := by
  intro f hf
  have : f.natDegree ≠ 0 := by
    intro h; rw [Polynomial.degree_eq_natDegree (by rintro rfl; simp at hf), h] at hf; simp at hf
  have h := Complex.exists_root (f := f) hf
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz⟩
