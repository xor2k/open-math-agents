import OMAStatements.S_mo_401944

open OMA.S_mo_401944

theorem OMA.solution : type_of% @OMA.S_mo_401944.main := by
  let f : ℝ →+ ℝ × ℝ :=
    { toFun := fun x => (x, 0)
      map_zero' := rfl
      map_add' := by intro x y; simp }
  let g : ℝ →+ ℝ × ℝ :=
    { toFun := fun x => (x, x)
      map_zero' := rfl
      map_add' := by intro x y; rfl }
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ⊤ (fun x : ℝ => (x, (0 : ℝ)))
    fun_prop
  · change ContDiff ℝ ⊤ (fun x : ℝ => (x, x))
    fun_prop
  · intro x
    rfl
  · intro x
    rfl
  · intro p
    by_cases h : ∃ z : ℂ, z ∈ p ∧ z ≠ 0
    · obtain ⟨z, hz, hn⟩ := h
      right
      apply top_unique
      intro w _
      have hw : (w / z) • z ∈ p := p.smul_mem (w / z) hz
      rwa [smul_eq_mul, div_mul_cancel₀ _ hn] at hw
    · left
      apply le_antisymm _ bot_le
      intro z hz
      have he : z = 0 := by
        by_contra hn
        exact h ⟨z, hz, hn⟩
      simpa [he]
  · intro x v
    exact ⟨rfl, rfl⟩
  · intro h
    have hf : ((1 : ℝ), (0 : ℝ)) ∈ Set.range f := ⟨1, rfl⟩
    rw [h] at hf
    obtain ⟨y, hy⟩ := hf
    have h₁ : y = 1 := congrArg Prod.fst hy
    have h₂ : y = 0 := congrArg Prod.snd hy
    exact one_ne_zero (h₁.symm.trans h₂)
