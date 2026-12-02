import OMAStatements.S_mo_225648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225648.main := by
  refine ⟨![![3/5, 3/10, 1/10], ![1/10, 1/5, 7/10]], ![3/10, 7/25, 21/50], ?_, ?_, ?_, ?_⟩
  · intro x
    fin_cases x <;> refine ⟨?_, ?_⟩ <;> simp [Fin.forall_fin_succ, Fin.sum_univ_succ] <;> norm_num
  · refine ⟨?_, ?_⟩ <;> simp [Fin.forall_fin_succ, Fin.sum_univ_succ] <;> norm_num
  · intro E
    have h : ∀ E : Finset (Fin 3), E = ∅ ∨ E = {0} ∨ E = {1} ∨ E = {2} ∨ E = {0,1} ∨ E = {0,2} ∨ E = {1,2} ∨ E = {0,1,2} := by decide
    rcases h E with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_⟩ <;>
      first
        | (refine ⟨0, ?_⟩; simp [Fin.sum_univ_succ]; norm_num; done)
        | (refine ⟨1, ?_⟩; simp [Fin.sum_univ_succ]; norm_num; done)
        | (refine ⟨0, ?_⟩; simp [Fin.sum_univ_succ]; done)
        | (refine ⟨1, ?_⟩; simp [Fin.sum_univ_succ]; done)
  · rintro ⟨μ, ⟨h0, h1⟩, h⟩
    have a := h 0
    have b := h 1
    have c := h 2
    simp [Fin.sum_univ_succ] at a b c h1
    nlinarith [h0 0, h0 1]
