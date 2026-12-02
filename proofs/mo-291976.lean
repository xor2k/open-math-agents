import OMAStatements.S_mo_291976
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_291976.main := by
  intro f g s ε hf hg hs hfin hae hε
  exact MeasureTheory.tendstoUniformlyOn_of_ae_tendsto hf hg hs hfin hae hε
