import OMAStatements.S_mo_372720
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372720.main := by
  intro K _ t ht T
  refine ⟨fun a => by simp [T], ?_⟩
  rintro ⟨p, hp, hT⟩
  have h1 : p (t, 1) = p (0, 1) := by
    have h := hT (0, 1)
    simpa [T] using h
  have h2 : p (t, 1) = p (t, 0) + p (0, 1) := by
    rw [← map_add]
    simp
  rw [h2, hp] at h1
  exact ht (by simpa using h1)
