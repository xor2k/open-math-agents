import OMAStatements.S_mo_402958
import Mathlib

open OMA.S_mo_402958

theorem OMA.solution : type_of% @OMA.S_mo_402958.main := by
  intro d a w ha
  have hsum : 0 ≤ ∑ j, (w j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg (w j))
  have hden : 0 < a + ∑ j, (w j) ^ 2 := by
    linarith
  refine ⟨div_pos zero_lt_one hden, ?_⟩
  gcongr
  linarith
