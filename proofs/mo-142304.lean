import OMAStatements.S_mo_142304

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_142304.main := by
  intro C _ _ S hS hg B
  constructor
  · intro h₁ h₂ e
    exact (cancel_epi S.g).mp e
  · intro k
    constructor
    · intro hk
      exact ⟨hS.desc k hk, hS.g_desc k hk⟩
    · rintro ⟨h, rfl⟩
      rw [← Category.assoc, S.zero, Limits.zero_comp]
