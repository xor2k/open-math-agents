import OMAStatements.S_mo_500169
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_500169.main := by
  intro p hp100 hp h2
  unfold OMA.S_mo_500169.H
  interval_cases p <;> first | (exfalso; revert hp; decide +kernel) | skip
  all_goals (first | exact absurd rfl h2 | skip)
  all_goals (intro t; revert t; decide +kernel)
