import OMAStatements.S_mo_304746

open OMA.S_mo_304746

theorem OMA.solution : type_of% @OMA.S_mo_304746.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ _ B E F G _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro f b x
      simp only [LinearMap.coe_restrictScalars]
      exact f.map_smul _ _
    · intro b x; rfl
    · intro f g hf hg b x
      simp only [LinearMap.comp_apply]
      rw [hf b x, hg b (f x)]
  · intro K _
    let B : Subalgebra K (K × K × K) :=
      { carrier := {p | p.1 = p.2.1}
        mul_mem' := by
          rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h1 h2
          simp_all
        add_mem' := by
          rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h1 h2
          simp_all
        algebraMap_mem' := fun r => by simp [Prod.algebraMap_apply] }
    refine ⟨B, ?_, ?_⟩
    · let f : (K × K × K) →ₗ[K] (K × K × K) :=
        { toFun := fun p => (p.2.1, p.1, p.2.2)
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      refine ⟨f, ?_, ?_⟩
      · rintro ⟨⟨a, b, c⟩, hb⟩ ⟨x, y, z⟩
        change a = b at hb
        subst hb
        simp [f]
      · intro h
        have := h (1, 0, 0) (1, 0, 0)
        simp [f] at this
    · let g : (K × K × K) →ₗ[K] (K × K × K) :=
        { toFun := fun p => (p.2.2, p.2.1, p.1)
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      refine ⟨g, ?_⟩
      intro h
      have := h ⟨(1, 1, 0), rfl⟩ (0, 0, 1)
      simp [g] at this
