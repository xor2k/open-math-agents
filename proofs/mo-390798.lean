import OMAStatements.S_mo_390798

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_390798.main := by
  intro C _ _
  constructor
  · intro A B A' B' i a j b sq hi
    exact (trivialCofibrations C).of_isPushout sq hi
  · intro A B i X hi
    exact (trivialCofibrations C).of_isPushout (IsPushout.of_coprod_inl_with_id i X) hi
