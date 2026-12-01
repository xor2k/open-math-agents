import OMAStatements.S_mo_128968

theorem OMA.solution : type_of% @OMA.S_mo_128968.main := by
  intro R _ V D _ _ _ _ ι κ b c E t u
  have range_eq_span (α : Type) (basis : Module.Basis α R V) (f : V →ₗ[R] R) :
      f.range = Ideal.span (Set.range (fun i => f (basis i))) := by
    change f.range = Submodule.span R (Set.range (fun i => f (basis i)))
    rw [LinearMap.range_eq_map, ← basis.span_eq, Submodule.map_span]
    exact congrArg (Submodule.span R) (Set.range_comp' f basis).symm
  -- The two changes of trivialization multiply by mutually inverse scalars.
  have range_le (a d : D ≃ₗ[R] R) :
      (a.toLinearMap.comp E).range ≤ (d.toLinearMap.comp E).range := by
    rintro _ ⟨v, rfl⟩
    have scalar (x : D) : a x = d x • a (d.symm 1) := by
      calc
        a x = a (d.symm (d x • (1 : R))) := by simp
        _ = d x • a (d.symm 1) := by rw [map_smul, map_smul]
    change a (E v) ∈ (d.toLinearMap.comp E).range
    rw [scalar, smul_eq_mul, mul_comm, ← smul_eq_mul]
    exact Submodule.smul_mem _ _ ⟨v, rfl⟩
  have same_range : (t.toLinearMap.comp E).range = (u.toLinearMap.comp E).range :=
    le_antisymm (range_le t u) (range_le u t)
  have ht := range_eq_span ι b (t.toLinearMap.comp E)
  have hu := range_eq_span κ c (u.toLinearMap.comp E)
  exact ⟨ht, same_range, ht.symm.trans (same_range.trans hu)⟩
