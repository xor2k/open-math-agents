import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3
import Mathlib

/-! A finite simple graph of diameter at most two and minimum degree at least three has a
cycle of length four or eight. -/

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R3.H1 :=
  OMA.R_Erdos64_erdos_64_R3_H1_R3.short_walks
