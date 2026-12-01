import OMAStatements.S_mo_298243

open CategoryTheory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

/-- Restriction along a boundary inclusion is a fibration because the pushout product of
that inclusion with any horn inclusion is anodyne. -/
theorem OMA.solution : type_of% @OMA.S_mo_298243.main := by
  intro Y _ n
  infer_instance
