import OMAStatements.S_oeis_a033212
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a033212.main) := by
  intro h
  have h2 := ((h 919 (by norm_num)).2.2.1).1 (Or.inr (by norm_num))
  obtain ⟨x, y, hxy⟩ := h2
  have hy : y < 7 := by nlinarith
  have hx : x < 31 := by nlinarith
  interval_cases y <;> interval_cases x <;> omega
