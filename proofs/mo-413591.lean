import OMAStatements.S_mo_413591

open OMA.S_mo_413591
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_413591.main := by
  intro C D hC hD fStar fSharp adj ι
  letI : fStar.IsRightAdjoint := ⟨fSharp, ⟨adj⟩⟩
  infer_instance
