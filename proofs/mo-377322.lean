import OMAStatements.S_mo_377322

open OMA.S_mo_377322
open MulOpposite

theorem OMA.solution : type_of% @OMA.S_mo_377322.main := by
  intro R M _ _ _ _ _
  let fromPoint (m : CentralPoints R M) : RegularBimoduleMaps R M := by
    refine ⟨(LinearMap.toSpanSingleton R M m.1).toAddMonoidHom, ?_, ?_⟩
    · intro a b
      exact mul_smul a b m.1
    · intro a b
      calc
        (a * b) • m.1 = a • (b • m.1) := mul_smul a b m.1
        _ = a • (op b • m.1) := congrArg (fun x : M => a • x) (m.2 b)
        _ = op b • (a • m.1) := smul_comm a (op b) m.1
  let e : RegularBimoduleMaps R M ≃ CentralPoints R M :=
    { toFun := fun f => ⟨f.1 1, fun r => by
        calc
          r • f.1 1 = f.1 r := by simpa only [mul_one] using (f.2.1 r 1).symm
          _ = op r • f.1 1 := by simpa only [one_mul] using f.2.2 1 r⟩
      invFun := fromPoint
      left_inv := fun f => by
        apply Subtype.ext
        apply AddMonoidHom.ext
        intro r
        change r • f.1 1 = f.1 r
        simpa only [mul_one] using (f.2.1 r 1).symm
      right_inv := fun m => by
        apply Subtype.ext
        exact one_smul R m.1 }
  exact ⟨e, fun _ => rfl⟩
