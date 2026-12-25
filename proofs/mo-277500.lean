import OMAStatements.S_mo_277500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277500.main := by
  intro π G _ _ _ x
  constructor
  · intro h
    refine ⟨zmultiplesHom G x, ⟨by simp, fun g n => ?_⟩, ?_⟩
    · rw [zmultiplesHom_apply, smul_comm, h g]
    · rintro f ⟨hf, -⟩
      ext
      simp [hf]
  · rintro ⟨f, ⟨hf, h⟩, -⟩ g
    rw [← hf]
    exact h g 1
