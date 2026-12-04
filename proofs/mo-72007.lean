import OMAStatements.S_mo_72007
open OMA.S_mo_72007

theorem OMA.solution : type_of% @OMA.S_mo_72007.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS _ f hf heq
    obtain ⟨U, hU⟩ := hS
    refine ⟨f U, ⟨?_, heq U hU⟩, ?_⟩
    · change ∀ p : Fin 3, some p ∈ ⋃₀ S → f U = 0
      rintro p ⟨V, hV, hp⟩
      rw [heq U hU V hV]
      exact (show ∀ q : Fin 3, some q ∈ V → f V = 0 from hf V hV) p hp
    · intro v hv
      exact hv.2 U hU
  · intros
    rfl
  · intro i
    change A i = ∅ ∨ none ∈ A i
    exact Or.inr (by simp [A])
  · intro i
    change B i = ∅ ∨ none ∈ B i
    exact Or.inr (by simp [B, A])
  · apply Set.eq_univ_of_forall
    intro x
    apply Set.mem_iUnion.mpr
    cases x with
    | none => exact ⟨0, by simp [A]⟩
    | some p =>
      by_cases hp : p = 0
      · subst p
        exact ⟨1, by change (some (0 : Fin 3) : X) ≠ some 1; decide⟩
      · exact ⟨0, by simpa [A] using hp⟩
  · apply Set.eq_univ_of_forall
    intro x
    apply Set.mem_iUnion.mpr
    cases x with
    | none => exact ⟨0, by simp [B, A]⟩
    | some p =>
      by_cases hp : p = 0
      · subst p
        exact ⟨1, by change (some (0 : Fin 3) : X) ≠ some 1; decide⟩
      · refine ⟨0, ?_⟩
        change (some p : X) ≠ some 0
        simpa using hp
  · intro i
    exact Set.Subset.rfl
  · refine ⟨fun _ _ _ => 1, ?_, ?_, ?_, ?_⟩
    · intro i j k hij hjk p hp
      have hcover : p = i ∨ p = j ∨ p = k := by omega
      have hm : p ∈ [i, j, k] := by simp [hcover]
      exact ((hp p hm) rfl).elim
    · intro i j k l hij hjk hkl
      omega
    · rintro ⟨b, hb, hd⟩
      have h01 : b 0 1 = 0 := by
        apply hb 0 1 (by decide) 2
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> change _ ≠ _ <;> decide
      have h02 : b 0 2 = 0 := by
        apply hb 0 2 (by decide) 1
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> change _ ≠ _ <;> decide
      have h12 : b 1 2 = 0 := by
        apply hb 1 2 (by decide) 0
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> change _ ≠ _ <;> decide
      have h := hd 0 1 2 (by decide) (by decide)
      norm_num [h01, h02, h12] at h
    · intro i j k hij hjk
      omega
