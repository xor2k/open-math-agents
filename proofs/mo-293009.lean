import OMAStatements.S_mo_293009

theorem OMA.solution : type_of% @OMA.S_mo_293009.main := by
  intro A V _ _ _ _ _ _ _ _
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h_scalar : ∀ (a : A), ∃ c : ℂ, ∀ w : V, a • w = c • w := by
    intro a
    let f : V →ₗ[ℂ] V :=
      { toFun := fun w => a • w
        map_add' := fun x y => smul_add a x y
        map_smul' := fun c x => by
          rw [RingHom.id_apply]
          have h1 : a • (c • x) = (a * algebraMap ℂ A c) • x := by
            rw [mul_smul, algebraMap_smul]
          have h2 : c • (a • x) = (algebraMap ℂ A c * a) • x := by
            rw [← algebraMap_smul A c (a • x), smul_smul]
          rw [h1, h2, mul_comm] }
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
    refine ⟨c, ?_⟩
    have h_eig := hc.exists_hasEigenvector
    obtain ⟨w, hfw⟩ := h_eig
    have hfw' : (a - algebraMap ℂ A c) • w = 0 := by
      have : f w = c • w := hfw.apply_eq_smul
      dsimp [f] at this
      rw [sub_smul, algebraMap_smul, this, sub_self]
    let g : V →ₗ[A] V :=
      { toFun := fun x => (a - algebraMap ℂ A c) • x
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun b x => by
          rw [RingHom.id_apply, smul_smul, smul_smul, mul_comm] }
    have hker : LinearMap.ker g = ⊤ := by
      rcases (eq_bot_or_eq_top (LinearMap.ker g)) with hbot | htop
      · exfalso
        have hmem : w ∈ LinearMap.ker g := hfw'
        rw [hbot, Submodule.mem_bot] at hmem
        exact hfw.2 hmem
      · exact htop
    intro u
    have hu : u ∈ LinearMap.ker g := by rw [hker]; trivial
    change (a - algebraMap ℂ A c) • u = 0 at hu
    rw [sub_smul, algebraMap_smul, sub_eq_zero] at hu
    exact hu
  let S : Submodule A V :=
    { carrier := Submodule.span ℂ {v}
      add_mem' := fun ha hb => Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun a x hx => by
        obtain ⟨c, hc⟩ := h_scalar a
        rw [hc x]
        exact Submodule.smul_mem _ c hx }
  have hS_ne_bot : S ≠ ⊥ := by
    intro hbot
    have hvS : v ∈ S := Submodule.subset_span (Set.mem_singleton v)
    rw [hbot, Submodule.mem_bot] at hvS
    exact hv hvS
  have hS_top : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hS_ne_bot
  have hspan : ∀ w : V, ∃ c : ℂ, c • v = w := by
    intro w
    have hwS : w ∈ S := by rw [hS_top]; trivial
    exact Submodule.mem_span_singleton.mp hwS
  exact finrank_eq_one v hv hspan
