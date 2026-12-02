import OMAStatements.S_mo_380336

open SimpleGraph OMA.S_mo_380336

theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (CompleteBipartiteGraph.bicoloring (Fin 3) (Fin 3)).colorable
  · rintro (i | i) <;> fin_cases i <;> decide
  · rintro ⟨c, hc, proper⟩
    have across (i j : Fin 3) : c (Sum.inl i) ≠ c (Sum.inr j) :=
      proper _ _ (by simp)
    have left₀ : c (Sum.inl 0) = 1 ∨ c (Sum.inl 0) = 2 := by
      simpa [L] using hc (Sum.inl 0)
    have left₁ : c (Sum.inl 1) = 1 ∨ c (Sum.inl 1) = 3 := by
      simpa [L] using hc (Sum.inl 1)
    have left₂ : c (Sum.inl 2) = 2 ∨ c (Sum.inl 2) = 3 := by
      simpa [L] using hc (Sum.inl 2)
    have right₀ : c (Sum.inr 0) = 1 ∨ c (Sum.inr 0) = 2 := by
      simpa [L] using hc (Sum.inr 0)
    have right₁ : c (Sum.inr 1) = 1 ∨ c (Sum.inr 1) = 3 := by
      simpa [L] using hc (Sum.inr 1)
    have right₂ : c (Sum.inr 2) = 2 ∨ c (Sum.inr 2) = 3 := by
      simpa [L] using hc (Sum.inr 2)
    rcases left₀ with h | h
    · -- Colour 1 on the left forces colours 2 and 3 on the right.
      have h₂ : c (Sum.inr 0) = 2 :=
        right₀.resolve_left fun he => across 0 0 (h.trans he.symm)
      have h₃ : c (Sum.inr 1) = 3 :=
        right₁.resolve_left fun he => across 0 1 (h.trans he.symm)
      exact left₂.elim (fun he => across 2 0 (he.trans h₂.symm))
        (fun he => across 2 1 (he.trans h₃.symm))
    · -- Colour 2 on the left forces colours 1 and 3 on the right.
      have h₁ : c (Sum.inr 0) = 1 :=
        right₀.resolve_right fun he => across 0 0 (h.trans he.symm)
      have h₃ : c (Sum.inr 2) = 3 :=
        right₂.resolve_left fun he => across 0 2 (h.trans he.symm)
      exact left₁.elim (fun he => across 1 0 (he.trans h₁.symm))
        (fun he => across 1 2 (he.trans h₃.symm))
