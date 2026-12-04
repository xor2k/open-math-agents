import OMAStatements.S_mo_371839

open OMA.S_mo_371839

theorem OMA.solution : type_of% @OMA.S_mo_371839.main := by
  intro K _ _ _ h
  rcases h with ⟨n, f, h₀, h₁⟩
  let z₀ : Ball K 0 := ⟨0, by rw [norm_zero]; exact zero_le_one⟩
  let z₁ : Ball K 1 := ⟨0, by simp⟩
  obtain ⟨_, L₀, _, _⟩ := h₀ z₀
  obtain ⟨_, L₁, _, _⟩ := h₁ z₁
  have heq : (0 : Coord K 1) = 1 := by
    apply L₁.injective
    apply L₀.symm.injective
    funext i
    exact Fin.elim0 i
  exact zero_ne_one (show (0 : K) = 1 from congrFun heq (0 : Fin 1))
