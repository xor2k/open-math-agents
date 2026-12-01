import OMAStatements.S_mo_491065

open OMA.S_mo_491065

/-- Every context entails values at least two, and a context omitting three
also entails one. Any premise entails every value above it. -/
private def entails (Γ : Finset Value) (b : Value) : Prop :=
  (∃ x ∈ Γ, x ≤ b) ∨ (1 ≤ b ∧ 3 ∉ Γ) ∨ 2 ≤ b

private theorem entails_of_le {Γ : Finset Value} {b c : Value}
    (h : entails Γ b) (hbc : b ≤ c) : entails Γ c := by
  rcases h with ⟨x, hx, hxb⟩ | ⟨hb, hΓ⟩ | hb
  · exact Or.inl ⟨x, hx, hxb.trans hbc⟩
  · exact Or.inr (Or.inl ⟨hb.trans hbc, hΓ⟩)
  · exact Or.inr (Or.inr (hb.trans hbc))

private theorem entails_insert {Γ : Finset Value} {a b : Value}
    (h : entails (insert a Γ) b) : a ≤ b ∨ entails Γ b := by
  rcases h with ⟨x, hx, hxb⟩ | ⟨hb, hΓ⟩ | hb
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl hxb
    · exact Or.inr (Or.inl ⟨x, hx, hxb⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hb, fun hx => hΓ (Finset.mem_insert_of_mem hx)⟩))
  · exact Or.inr (Or.inr (Or.inr hb))

theorem OMA.solution : type_of% @OMA.S_mo_491065.main := by
  have top (Γ : Finset Value) : entails Γ 3 := Or.inr (Or.inr (by decide))
  refine ⟨entails, ?_, ?_, ?_⟩
  · refine ⟨?_, top, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun Γ a ha => Or.inl ⟨a, ha, le_rfl⟩
    · exact fun Γ a h => entails_of_le h (Fin.zero_le a)
    · intro Γ a b
      constructor
      · intro h
        exact ⟨entails_of_le h (min_le_left _ _), entails_of_le h (min_le_right _ _)⟩
      · rintro ⟨ha, hb⟩
        rcases min_choice a b with h | h
        · rwa [h]
        · rwa [h]
    · exact fun Γ a b h => entails_of_le h (le_max_left _ _)
    · exact fun Γ a b h => entails_of_le h (le_max_right _ _)
    · intro Γ a b c hmax ha hb
      rcases le_total a b with hab | hba
      · have hb' : entails Γ b := by simpa only [max_eq_right hab] using hmax
        exact (entails_insert hb).elim (entails_of_le hb') id
      · have ha' : entails Γ a := by simpa only [max_eq_left hba] using hmax
        exact (entails_insert ha).elim (entails_of_le ha') id
    · intro Γ a b h
      by_cases hab : a ≤ b
      · simpa only [implication, if_pos hab] using top Γ
      · simpa only [implication, if_neg hab] using (entails_insert h).resolve_left hab
    · intro Γ a b ha himp
      by_cases hab : a ≤ b
      · exact entails_of_le ha hab
      · simpa only [implication, if_neg hab] using himp
  · refine ⟨{2}, 3, 1, ?_, ?_⟩
    · simp [entails, Finset.mem_singleton]
    · simp [entails, Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or]
  · refine ⟨3, 2, 1, ?_, ?_, ?_⟩
    all_goals simp [entails, Finset.mem_singleton]
