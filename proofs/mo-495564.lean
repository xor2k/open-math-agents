import OMAStatements.S_mo_495564

theorem OMA.solution : type_of% @OMA.S_mo_495564.main := by
  refine ⟨?_, ?_⟩
  · intro X0 X1 X2 d0 d1 s0 f0 f1 f2 hd0s hd1s h01 h02 h12 leftOuter rightOuter
    refine ⟨?_, ?_⟩
    · intro hL f
      obtain ⟨σ, hσ2, hσ1⟩ := hL f (s0 (d1 f)) (by rw [hd1s])
      refine ⟨f0 σ, σ, ?_, ?_, hσ2, rfl, hσ1⟩
      · rw [← hσ2, h02 σ]
      · rw [h01 σ, hσ1, hd0s]
    · intro hR f
      obtain ⟨σ, hσ0, hσ1⟩ := hR f (s0 (d0 f)) (by rw [hd0s])
      refine ⟨f2 σ, σ, ?_, ?_, hσ0, rfl, hσ1⟩
      · rw [← h02 σ, hσ0]
      · rw [← h12 σ, hσ1, hd1s]
  · intro X0 X1 X2 d0 d1 s0 f0 f1 f2
    refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ hbc
      dsimp only [d0, d1] at hbc
      subst c
      exact ⟨⟨(a, b, d), hab, hcd⟩, rfl, rfl⟩
    · intro hL
      have h := hL ⟨(0, 1), by decide⟩ ⟨(0, 0), by decide⟩ rfl
      obtain ⟨⟨⟨a, b, c⟩, hab, hbc⟩, h2, h1⟩ := h
      have h1' : a = 0 ∧ c = 0 := by
        have := congrArg Subtype.val h1
        exact Prod.mk.inj this
      have h2' : a = 0 ∧ b = 1 := by
        have := congrArg Subtype.val h2
        exact Prod.mk.inj this
      rw [h2'.2, h1'.2] at hbc
      dsimp only at hbc
      exact absurd hbc (by decide)
    · intro hR
      have h := hR ⟨(0, 1), by decide⟩ ⟨(1, 1), by decide⟩ rfl
      obtain ⟨⟨⟨a, b, c⟩, hab, hbc⟩, h0, h1⟩ := h
      have h1' : a = 1 ∧ c = 1 := by
        have := congrArg Subtype.val h1
        exact Prod.mk.inj this
      have h0' : b = 0 ∧ c = 1 := by
        have := congrArg Subtype.val h0
        exact Prod.mk.inj this
      rw [h1'.1, h0'.1] at hab
      dsimp only at hab
      exact absurd hab (by decide)
