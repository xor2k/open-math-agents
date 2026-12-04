import OMAStatements.S_mo_202553

open OMA.S_mo_202553

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202553.main) := by
  intro h
  let H : Empty → Ideal ℚ := fun i => i.elim
  have he := h ℚ ℚ Empty (⊥ : Ideal ℚ) H (fun i => i.elim)
  have hm : (1 : ℚ) ∈ closureIdeal (⊥ : Ideal ℚ) (⨆ i, H i) := by
    change ∀ s ∈ (⊥ : Ideal ℚ), ∃ n : ℕ, s ^ n * (1 : ℚ) ∈ (⨆ i, H i)
    intro s hs
    have hz : s = 0 := by simpa using hs
    exact ⟨1, by simp [hz]⟩
  rw [he] at hm
  have hb : (⨆ i, closureIdeal (⊥ : Ideal ℚ) (H i)) = ⊥ :=
    le_antisymm (iSup_le fun i => i.elim) bot_le
  rw [hb] at hm
  exact one_ne_zero (Ideal.mem_bot.mp hm)
