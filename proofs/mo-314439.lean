import OMAStatements.S_mo_314439
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_314439.main := by
  intro X d d' A B r p hA hB h
  constructor
  · intro x hx
    have := (h p x).2
    simp only [Set.mem_setOf_eq] at *
    rw [lt_div_iff₀ hB] at hx
    linarith
  · intro x hx
    have := (h p x).1
    simp only [Set.mem_setOf_eq] at *
    rw [lt_div_iff₀ hA]
    linarith
