import OMAStatements.S_mo_471139
import Mathlib
namespace H471139
open OMA.S_mo_471139
lemma c1 : countExcedance 1 = 1 := by decide
lemma c2 : countExcedance 2 = 3 := by decide
lemma c3 : countExcedance 3 = 1 := by decide
end H471139

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471139.main) := by
  intro h
  have := h 0 1 1 1 0 (by norm_num) (by norm_num)
  simp [OMA.S_mo_471139.shifted, OMA.S_mo_471139.proposal, OMA.S_mo_471139.rowSum, OMA.S_mo_471139.block, OMA.S_mo_471139.coefficient, Finset.sum_range_succ, H471139.c1, H471139.c2, H471139.c3, OMA.S_mo_471139.weight] at this
