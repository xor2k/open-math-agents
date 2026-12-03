import OMAStatements.S_mo_137659
open OMA.S_mo_137659

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hx : (x ^ 2 - 1) ^ 2 = 0 := by
      linarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hy : (y ^ 2 - 1) ^ 2 = 0 := by
      linarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have signs (z : ℝ) (hz : (z ^ 2 - 1) ^ 2 = 0) : z = 1 ∨ z = -1 := by
      have hz' : z ^ 2 - 1 = 0 := by
        simpa using hz
      have hp : (z - 1) * (z + 1) = 0 := by
        nlinarith only [hz']
      rcases mul_eq_zero.mp hp with hp | hp
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases signs x hx with hx | hx <;> rcases signs y hy with hy | hy <;> simp [hx, hy]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
