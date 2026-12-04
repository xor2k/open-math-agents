import OMAStatements.S_arxiv_1809_05982
import Mathlib

open OMA.S_arxiv_1809_05982

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_05982.main := by
  intro R _inst I l η t ht hη
  have h : (1 + t) ^ 2 - (1 + l - η) * (1 + t) + l = l * t ^ 2 := by
    rw [hη]
    ring
  refine ⟨h, ?_⟩
  rw [h, pow_two, pow_two]
  apply Ideal.mul_mem_left
  apply Ideal.mul_mem_mul <;> exact ht
