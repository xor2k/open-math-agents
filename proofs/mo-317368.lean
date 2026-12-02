import OMAStatements.S_mo_317368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317368.main := by
  intro p _ F a h
  obtain ⟨z, hz, h2, -⟩ := hensels_lemma (F := F) (a := a) (by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h)
  refine ⟨z, ?_, ?_⟩
  · simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz
  · simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h2
