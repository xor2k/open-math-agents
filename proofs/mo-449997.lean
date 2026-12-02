import OMAStatements.S_mo_449997

open OMA.S_mo_449997

/-- The edgeless graph on two vertices has no edge to double, and its empty decomposition
has total contribution zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449997.main) := by
  intro hmain
  have hRigid : IsRigidInPlane (⊥ : SimpleGraph (Fin 2)) :=
    (hmain 2 ⊥).mpr (by
      intro e he
      simp at he)
  have h := hRigid 0 (fun _ => ⊥) (by intro i; exact Fin.elim0 i) (by simp)
  norm_num at h
