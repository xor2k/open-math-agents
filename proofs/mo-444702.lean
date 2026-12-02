import OMAStatements.S_mo_444702

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_444702.main := by
  intro X _ μ S
  exact measure_iUnion_null_iff.symm
