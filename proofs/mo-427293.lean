import OMAStatements.S_mo_427293

open OMA.S_mo_427293

theorem OMA.solution : type_of% @OMA.S_mo_427293.main := by
  let C : StarPoset Bool :=
    { tensor := (· && ·)
      unit := true
      internalHom := fun a b => !a || b
      dualizing := false
      tensor_assoc := by
        intro a b c
        cases a <;> cases b <;> cases c <;> rfl
      tensor_comm := by
        intro a b
        cases a <;> cases b <;> rfl
      unit_tensor := by
        intro a
        rfl
      tensor_mono := by
        intro a b c d hab hcd
        cases a <;> cases b <;> cases c <;> cases d <;>
          revert hab hcd <;> decide
      closed := by
        intro a b c
        cases a <;> cases b <;> cases c <;> decide
      double_dual := by
        intro a
        cases a <;> rfl }
  refine ⟨Bool, inferInstance, C, ?_, false, true, ?_⟩ <;> decide
