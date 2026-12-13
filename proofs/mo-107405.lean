import OMAStatements.S_mo_107405
import Mathlib.Algebra.Homology.HomologicalComplexLimits

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_107405.main := by
  intro A ι _ _ c C D h
  constructor
  · intro hh i
    infer_instance
  · exact HomologicalComplex.epi_of_epi_f h
