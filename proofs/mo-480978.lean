import OMAStatements.S_mo_480978

open OMA.S_mo_480978 Set

private theorem candidates_eq_play {n : ℕ} (h : Hist n) :
    candidates h = {d | play d h.length = h} := by
  induction h with
  | nil => simp [candidates, play]
  | cons r h ih =>
    ext d
    have hmem : d ∈ candidates h ↔ play d h.length = h := by rw [ih]; rfl
    simp only [candidates, mem_ofPred_eq, hmem, List.length_cons, play, List.cons.injEq, strategy]
    constructor
    · rintro ⟨ht, hr⟩
      exact ⟨by simpa only [ht] using hr, ht⟩
    · rintro ⟨hr, ht⟩
      exact ⟨ht, by simpa only [ht] using hr⟩

theorem OMA.solution : type_of% @OMA.S_mo_480978.main := by
  classical
  intro n _ h i x _ _ _ b
  let score := fun a : Bool => mass i x (candidates h ∩ {d | win h d i a})
  have hscore : score b ≤ score (strategy h i x) := by
    by_cases hle : score false ≤ score true
    · have hv : strategy h i x = true := decide_eq_true hle
      rw [hv]
      cases b
      · exact hle
      · exact le_rfl
    · have hv : strategy h i x = false := decide_eq_false hle
      rw [hv]
      cases b
      · exact le_rfl
      · exact le_of_not_ge hle
  dsimp only [score] at hscore
  rw [candidates_eq_play h] at hscore
  exact ENNReal.div_le_div_right hscore _
