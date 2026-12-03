import OMAStatements.S_mo_202834

open OMA.S_mo_202834

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by
  intro K _ σ z w
  simp only [map_sub]
  congr 1 <;> ring
