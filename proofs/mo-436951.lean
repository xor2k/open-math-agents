import OMAStatements.S_mo_436951
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436951.main := by
  intro C unit X sum tensor h
  rintro ⟨d, h1, hs, ht⟩
  have h2 : d X * d X = 1 + d X := by
    rw [← ht, h, hs, h1]
  rcases Nat.lt_or_ge (d X) 2 with h3 | h3
  · interval_cases d X <;> omega
  · nlinarith
