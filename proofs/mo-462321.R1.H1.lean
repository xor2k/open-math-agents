import OMAReductions.R_mo_462321_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_462321_R1.H1 := by
  unfold OMA.R_mo_462321_R1.H1
  intro h
  apply Function.Injective.nat_tendsto_atTop
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (h i j hlt hij).elim
  · exact heq
  · exact (h j i hgt hij.symm).elim
