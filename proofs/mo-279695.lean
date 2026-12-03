import OMAStatements.S_mo_279695
open OMA.S_mo_279695

theorem OMA.solution : type_of% @OMA.S_mo_279695.main := by
  intro x y P Q hr hd
  dsimp only
  field_simp [hr, hd] <;> ring
