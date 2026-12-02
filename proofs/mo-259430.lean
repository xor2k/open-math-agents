import OMAStatements.S_mo_259430
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259430.main := by
  intro s
  exact Besicovitch.ae_tendsto_measure_inter_div MeasureTheory.volume s
