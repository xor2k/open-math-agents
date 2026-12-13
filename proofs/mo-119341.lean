import OMAStatements.S_mo_119341

open OMA.S_mo_119341

theorem OMA.solution : type_of% @OMA.S_mo_119341.main := by
  intro k R M _ _ _ _ _ _ _
  refine ⟨⟨?_⟩, ⟨(KaehlerDifferential.linearMapEquivDerivation k R).symm⟩⟩
  refine
    { toFun := fun f => Derivation.mk' f.val ?_
      invFun := fun D => ⟨D.toLinearMap, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · intro a b
    have h := DFunLike.congr_fun (DFunLike.congr_fun (LinearMap.mem_ker.mp f.property) a) b
    change f.val (a * b) - a • f.val b - b • f.val a = 0 at h
    rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm] at h
    exact h
  · apply LinearMap.mem_ker.mpr
    ext a b
    change D (a * b) - a • D b - b • D a = 0
    rw [D.leibniz, add_sub_cancel_left, sub_self]
