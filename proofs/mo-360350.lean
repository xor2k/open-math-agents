import OMAStatements.S_mo_360350

open OMA.S_mo_360350

theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  let i : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  let f : A →ₗ[A] (Fin (k + 1) → A) :=
    { toFun := fun a _ => a
      map_add' := by
        intro a b
        rfl
      map_smul' := by
        intro c a
        rfl }
  let g : (Fin (k + 1) → A) →ₗ[A] A :=
    { toFun := fun x => x i
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro c x
        rfl }
  refine ⟨f, g, ?_⟩
  apply LinearMap.ext
  intro a
  rfl
