import OMAStatements.S_mo_464095

theorem OMA.solution : type_of% @OMA.S_mo_464095.main := by
  intro B E G C instG instA π s hs hπ hfree
  have hinj : Function.Injective (fun p : B × G => p.2 • s p.1) := by
    rintro ⟨b, g⟩ ⟨b', g'⟩ h
    simp only at h
    have hb : b = b' := by
      have h0 := congrArg π h
      rw [hπ, hπ, hs, hs] at h0
      exact h0
    subst hb
    obtain ⟨k, _, huniq⟩ := hfree (s b) (g • s b) (hπ g (s b)).symm
    have h1 : g = k := huniq g rfl
    have h2 : g' = k := huniq g' h.symm
    rw [Prod.mk.injEq]
    exact ⟨rfl, h1.trans h2.symm⟩
  have hsurj : Function.Surjective (fun p : B × G => p.2 • s p.1) := by
    intro x
    obtain ⟨g, hg, _⟩ := hfree (s (π x)) x (hs (π x))
    exact ⟨(π x, g), hg⟩
  obtain ⟨e, he⟩ : ∃ e : B × G ≃ E, ∀ b g, e (b, g) = g • s b :=
    ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun _ _ => rfl⟩
  refine ⟨e, he, ?_, ?_⟩
  · rintro ⟨b, g⟩
    rw [he, hπ, hs]
  · intro F
    refine ⟨fun x => F (e.symm x).1 (e.symm x).2, ?_, ?_⟩
    · intro b g
      show F (e.symm (e (b, g))).1 (e.symm (e (b, g))).2 = F b g
      rw [Equiv.symm_apply_apply]
    · intro H hH
      funext x
      obtain ⟨⟨b, g⟩, rfl⟩ := e.surjective x
      show H (e (b, g)) = F (e.symm (e (b, g))).1 (e.symm (e (b, g))).2
      rw [hH, Equiv.symm_apply_apply]
