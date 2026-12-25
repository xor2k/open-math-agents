import OMAStatements.S_mo_423071

open OMA.S_mo_423071

private lemma cocycle_ext {W H : Type*} [Group W] [Group H] {σ : W →* MulAut H}
    {c₁ c₂ : Cocycle W H σ} (h : ∀ w, c₁.toFun w = c₂.toFun w) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact funext h

theorem OMA.solution : type_of% @OMA.S_mo_423071.main := by
  intro W H _ _ σ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    apply cocycle_ext; intro w
    simp [coboundaryAct]
  · intro g₁ g₂ c
    apply cocycle_ext; intro w
    simp [coboundaryAct, mul_assoc]
  · intro P _ hP
    dsimp only
    let σbar : (W ⧸ P) →* MulAut H := QuotientGroup.lift P σ hP
    let infl : Cocycle (W ⧸ P) H σbar → Cocycle W H σ := fun c =>
      ⟨fun w => c.toFun (QuotientGroup.mk w), fun w₁ w₂ => by
        have h := c.map_mul' (QuotientGroup.mk w₁) (QuotientGroup.mk w₂)
        change c.toFun (QuotientGroup.mk (w₁ * w₂)) =
          c.toFun (QuotientGroup.mk w₁) * σ w₁ (c.toFun (QuotientGroup.mk w₂)) at h
        exact h⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c₁ c₂ h
      apply cocycle_ext; intro q
      induction q using QuotientGroup.induction_on with
      | H w => exact congrFun (congrArg Cocycle.toFun h) w
    · intro g c
      apply cocycle_ext; intro w
      simp only [coboundaryAct]
      rfl
    · ext c
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨c', rfl⟩ p hp
        have h1 : c'.toFun (1 : W ⧸ P) = 1 := by
          have := c'.map_mul' 1 1
          simp at this
          exact this
        simpa [infl, (QuotientGroup.eq_one_iff p).mpr hp] using h1
      · intro htriv
        have hwell : ∀ w₁ w₂ : W, QuotientGroup.mk (s := P) w₁ = QuotientGroup.mk w₂ →
            c.toFun w₁ = c.toFun w₂ := by
          intro w₁ w₂ heq
          have hmem : w₁⁻¹ * w₂ ∈ P := (QuotientGroup.eq).mp heq
          have hw₂ : w₂ = w₁ * (w₁⁻¹ * w₂) := by group
          rw [hw₂, c.map_mul', htriv _ hmem, map_one, mul_one]
        let f : W ⧸ P → H := Quotient.lift c.toFun fun w₁ w₂ h => hwell w₁ w₂ (Quotient.sound h)
        refine ⟨⟨f, ?_⟩, ?_⟩
        · intro q₁ q₂
          induction q₁ using QuotientGroup.induction_on with
          | H w₁ =>
            induction q₂ using QuotientGroup.induction_on with
            | H w₂ =>
              change c.toFun (w₁ * w₂) = c.toFun w₁ * σ w₁ (c.toFun w₂)
              exact c.map_mul' w₁ w₂
        · apply cocycle_ext; intro w
          rfl
  · intro K _ n g c w
    simp only [coboundaryAct, MonoidHom.one_apply, MulAut.one_apply]
    change Matrix.trace (g.val * (c.toFun w).val * (g⁻¹).val) = Matrix.trace (c.toFun w).val
    rw [Matrix.trace_mul_cycle, show (g⁻¹).val * g.val = 1 from congrArg Units.val (inv_mul_cancel g),
        Matrix.one_mul]
