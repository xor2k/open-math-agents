import OMAStatements.S_mo_450112

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_450112.main := by
  refine ⟨-3125 * X ^ 32 + 3125 * X ^ 28 - 4375 * X ^ 24 + 2750 * X ^ 20 -
    2025 * X ^ 16 + 851 * X ^ 12 - 405 * X ^ 8 + 110 * X ^ 4 - 35, ?_⟩
  unfold OMA.S_mo_450112.approximation
  ring
