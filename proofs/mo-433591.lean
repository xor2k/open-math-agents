import OMAStatements.S_mo_433591

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  refine ⟨(ZMod.natCast_self (n + 3)).symm, fun i => Nat.cast_succ i, ?_⟩
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun x => ⟨x.val, ZMod.val_lt x⟩, ?_, ?_⟩
  · intro i
    ext
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  · intro x
    exact ZMod.natCast_zmod_val x
