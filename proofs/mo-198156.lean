import OMAStatements.S_mo_198156

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  refine ⟨?_, ?_⟩
  · intro p q h
    rcases p with ⟨x₁, y₁⟩
    rcases q with ⟨x₂, y₂⟩
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, neg_inj.mp h.2⟩
  · intro x y hxy
    refine ⟨?_, ?_⟩
    · linear_combination hxy
    · constructor
      · intro hy
        have hy0 : y = 0 := by linarith
        refine ⟨?_, hy0⟩
        have hx : (x - 1) * (x + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hx with h1 | h1
        · left; linarith
        · right; linarith
      · rintro ⟨_, hy0⟩
        linarith
