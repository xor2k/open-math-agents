import OMAStatements.S_mo_215584
import Mathlib
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_215584.main := by
  intro n K h1 h2
  exact closure_convexHull_extremePoints h1 h2
