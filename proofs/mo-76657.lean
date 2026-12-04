import OMAStatements.S_mo_76657
open OMA.S_mo_76657

theorem OMA.solution : type_of% @OMA.S_mo_76657.main := by
  classical
  intro n rank f
  constructor
  · rintro ⟨B, hsome, hunique, hsupplied, hblock, hrank⟩
    choose g hg using hsome
    have selected (t : Triple n) (s : Sign) (hs : B t s = true) : g t = s := by
      by_contra hne
      rcases hunique t (g t) s hne with h | h
      · simp [hg t] at h
      · simp [hs] at h
    refine ⟨g, ?_, ?_, ?_⟩
    · intro t s hs
      exact selected t s (hsupplied t s hs)
    · intro k a b c d ha hb hc hd
      by_contra hbad
      obtain ⟨i, hi⟩ :=
        hblock k a b c d ha hb hc hd (fun i => g (slots k a b c d i)) hbad
      have h := (hg (slots k a b c d i)).symm.trans hi
      contradiction
    · intro htrue
      obtain ⟨hzero, hswap₁, hswap₂, t, s, hs, hB⟩ := hrank htrue
      refine ⟨⟨?_, ?_, ?_⟩, t, ?_⟩
      · intro a b c hrep
        by_contra hne
        have h := hzero a b c (g (a,b,c)) hrep hne
        simp [hg (a,b,c)] at h
      · intro a b c
        by_contra hne
        rcases hswap₁ a b c (g (a,b,c)) (g (b,a,c)) hne with h | h
        · simp [hg (a,b,c)] at h
        · simp [hg (b,a,c)] at h
      · intro a b c
        by_contra hne
        rcases hswap₂ a b c (g (a,b,c)) (g (a,c,b)) hne with h | h
        · simp [hg (a,b,c)] at h
        · simp [hg (a,c,b)] at h
      · simpa only [selected t s hB] using hs
  · rintro ⟨g, hsupplied, hgood, hrank⟩
    let B : Triple n → Sign → Bool := fun t s => decide (g t = s)
    have hon (t : Triple n) (s : Sign) : B t s = true ↔ g t = s := by
      simp [B]
    have hoff (t : Triple n) (s : Sign) : B t s = false ↔ g t ≠ s := by
      simp [B]
    refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact ⟨g t, (hon t (g t)).mpr rfl⟩
    · intro t s r hne
      by_cases hs : g t = s
      · exact Or.inr ((hoff t r).mpr (fun hr => hne (hs.symm.trans hr)))
      · exact Or.inl ((hoff t s).mpr hs)
    · intro t s hs
      exact (hon t s).mpr (hsupplied t s hs)
    · intro k a b c d ha hb hc hd p hbad
      by_contra hn
      have hp : p = fun i => g (slots k a b c d i) := by
        funext i
        by_contra hi
        exact hn ⟨i, (hoff _ _).mpr (Ne.symm hi)⟩
      apply hbad
      rw [hp]
      exact hgood k a b c d ha hb hc hd
    · intro htrue
      obtain ⟨⟨hzero, hswap₁, hswap₂⟩, t, ht⟩ := hrank htrue
      refine ⟨?_, ?_, ?_, ⟨t, g t, ht, (hon t (g t)).mpr rfl⟩⟩
      · intro a b c s hrep hne
        apply (hoff _ _).mpr
        intro hs
        exact hne (hs ▸ hzero a b c hrep)
      · intro a b c s r hne
        by_cases hs : g (a,b,c) = s
        · right
          apply (hoff _ _).mpr
          intro hr
          exact hne (by simpa only [hs, hr] using hswap₁ a b c)
        · exact Or.inl ((hoff _ _).mpr hs)
      · intro a b c s r hne
        by_cases hs : g (a,b,c) = s
        · right
          apply (hoff _ _).mpr
          intro hr
          exact hne (by simpa only [hs, hr] using hswap₂ a b c)
        · exact Or.inl ((hoff _ _).mpr hs)
