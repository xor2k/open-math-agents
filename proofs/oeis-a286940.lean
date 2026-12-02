import OMAStatements.S_oeis_a286940
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a286940.main := by
  intro n h1 h2
  interval_cases n <;> simp [OMA.S_oeis_a286940.a286940]
