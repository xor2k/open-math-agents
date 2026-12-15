import OMAStatements.S_mo_203174

open OMA.S_mo_203174 SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_203174.main := by
  intro X Γ _ _ φ
  have gen (g : Γ) (x : X) : φ g x * x⁻¹ ∈ augSubgroup φ :=
    Subgroup.subset_closure ⟨g, x, rfl⟩
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, augSubgroup, Subgroup.closure_le]
    rintro _ ⟨g, x, rfl⟩
    change (inl (φ g x * x⁻¹) : X ⋊[φ] Γ) ∈ commutator _
    rw [map_mul, map_inv, inl_aut, map_inv]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · rw [commutator_eq_closure, Subgroup.closure_le]
    intro z hz
    obtain ⟨a, b, rfl⟩ := mem_commutatorSet_iff.mp hz
    refine ⟨_, (augSubgroup φ).mul_mem (gen a.right b.left)
      ((augSubgroup φ).inv_mem (gen b.right a.left)), ?_⟩
    rw [commutatorElement_def, mul_assoc (a * b), ← mul_inv_rev, eq_comm, mul_inv_eq_iff_eq_mul]
    ext
    · simp [mul_comm, mul_left_comm, mul_assoc]
    · simp [mul_comm]
