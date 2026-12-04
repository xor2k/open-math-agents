import OMAStatements.S_mo_273665
open OMA.S_mo_273665
open CategoryTheory CategoryTheory.Limits
open ZeroObject

theorem OMA.solution : type_of% @OMA.S_mo_273665.main := by
  intro A B _ _ _ _ _ _ F _ _ M i
  cases i with
  | zero =>
    exact ⟨M, ⟨F.rightDerivedZeroIsoSelf.app M⟩⟩
  | succ i =>
    exact ⟨0, ⟨IsZero.iso (F.isZero_rightDerived_obj_injective_succ i M)
      (F.map_isZero (isZero_zero A))⟩⟩
