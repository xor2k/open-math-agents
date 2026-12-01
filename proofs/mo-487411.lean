import OMAStatements.S_mo_487411

theorem OMA.solution : type_of% @OMA.S_mo_487411.main := by
  intro E T _ _ _ equivariant
  let i : E →* T :=
    { toFun := fun e => e • (1 : T)
      map_one' := one_smul E (1 : T)
      map_mul' := fun e f => by
        simpa only [mul_one] using (equivariant e f (1 : T) 1).symm }
  refine ⟨i, fun _ => rfl, ?_⟩
  intro z hz
  obtain ⟨e, rfl⟩ := MonoidHom.mem_range.mp hz
  apply Subgroup.mem_center_iff.mpr
  intro t
  change t * (e • (1 : T)) = (e • (1 : T)) * t
  calc
    t * (e • (1 : T)) = e • t := by
      simpa only [one_smul, one_mul, mul_one] using equivariant 1 e t 1
    _ = (e • (1 : T)) * t := by
      simpa only [one_smul, one_mul, mul_one] using (equivariant e 1 1 t).symm
