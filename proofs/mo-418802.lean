import OMAStatements.S_mo_418802

/-- A minimal proper refinement of a filter is an ultrafilter. -/
theorem OMA.solution : type_of% @OMA.S_mo_418802.main := by
  intro α F hF
  exact F.exists_ultrafilter_le
