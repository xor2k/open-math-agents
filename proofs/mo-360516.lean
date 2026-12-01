import OMAStatements.S_mo_360516

theorem OMA.solution : type_of% @OMA.S_mo_360516.main := by
  intro F _ _ n A B
  let E := Module.End.eigenspace (Matrix.toLin' (A * B)) 1
  -- Left multiplication fixes a matrix exactly when it fixes each column.
  have mem_iff (C : Matrix (Fin n) (Fin n) F) (j : Fin n) :
      C.col j ∈ E ↔ ∀ i, (A * B * C) i j = C i j := by
    change C.col j ∈ Module.End.eigenspace (Matrix.toLin' (A * B)) 1 ↔ _
    rw [Module.End.mem_eigenspace_iff, one_smul, Matrix.toLin'_apply]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  let columns : {C : Matrix (Fin n) (Fin n) F // A * B * C = C} ≃ (Fin n → E) :=
    { toFun := fun C j =>
        ⟨C.val.col j, (mem_iff C.val j).2 fun i =>
          congrArg (fun M : Matrix (Fin n) (Fin n) F => M i j) C.property⟩
      invFun := fun v =>
        ⟨Matrix.of (fun i j => (v j).val i), by
          apply Matrix.ext
          intro i j
          exact (mem_iff (Matrix.of (fun i j => (v j).val i)) j).1 (v j).property i⟩
      left_inv := fun C => Subtype.ext rfl
      right_inv := fun v => funext fun j => Subtype.ext rfl }
  rw [Nat.card_congr columns, Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := F),
    ← pow_mul, Nat.mul_comm]
