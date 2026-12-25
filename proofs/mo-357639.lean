import OMAStatements.S_mo_357639

theorem OMA.solution : type_of% @OMA.S_mo_357639.main := by
  intro M m₁ m₂ e₁ e₂ l₁ r₁ l₂ r₂ ic
  have he : e₁ = e₂ := by
    have h := ic e₂ e₁ e₁ e₂
    simp only [l₁, r₁, l₂, r₂] at h
    exact h
  have l₂' : ∀ a, m₂ e₁ a = a := by
    intro a
    rw [he]
    exact l₂ a
  have r₂' : ∀ a, m₂ a e₁ = a := by
    intro a
    rw [he]
    exact r₂ a
  have heq : ∀ a b, m₁ a b = m₂ a b := by
    intro a b
    have h := ic a e₁ e₁ b
    rw [r₂', l₂', r₁, l₁] at h
    exact h
  have hcomm : ∀ a b, m₁ a b = m₁ b a := by
    intro a b
    have h := ic e₁ a b e₁
    rw [l₂', r₂', l₁, r₁] at h
    rw [h, heq]
  refine ⟨he, heq, hcomm, ?_⟩
  intro a b c
  have h := ic a b e₁ c
  rw [l₂', r₁, ← heq, ← heq] at h
  exact h
