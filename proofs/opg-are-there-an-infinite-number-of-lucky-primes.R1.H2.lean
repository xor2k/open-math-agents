import OMAReductions.R_opg_are_there_an_infinite_number_of_lucky_primes_R1
import Mathlib

theorem OMA.solution : OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1.H2 := by
  intro h
  exact h.mono (by
    intro p hp
    exact ⟨hp.1, hp.2.1⟩)
