import OMAStatements.S_mo_266241

namespace OMA.S_mo_266241

lemma mem_reachable_iff {V : Type} [DecidableEq V] (skip : Bool) :
    ∀ (groups : List (Finset (Finset V))) (s p : Finset V × ℕ),
      p ∈ reachable skip groups s ↔
        ∃ cs, valid skip groups cs ∧ applyChoices s cs = p
  | [], s, p => by
    simp only [reachable, Finset.mem_singleton, eq_comm]
    constructor
    · rintro rfl
      exact ⟨[], trivial, rfl⟩
    · rintro ⟨cs, hval, happ⟩
      cases cs with
      | nil => exact happ.symm
      | cons b bs => exact False.elim hval
  | A :: rest, s, p => by
    have ih_take := fun B => mem_reachable_iff skip rest (s.1 ∪ B, s.2 + 1) p
    have ih_skip := mem_reachable_iff skip rest s p
    cases skip
    · simp only [reachable, Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion]
      constructor
      · rintro ⟨B, hB, hp⟩
        rcases (ih_take B).mp hp with ⟨bs, hbs, happ⟩
        exact ⟨some B :: bs, ⟨hB, hbs⟩, happ⟩
      · rintro ⟨cs, hval, happ⟩
        cases cs with
        | nil => exact False.elim hval
        | cons b bs =>
          cases b with
          | none => exact False.elim (Bool.false_ne_true hval.1)
          | some B =>
            exact ⟨B, hval.1, (ih_take B).mpr ⟨bs, hval.2, happ⟩⟩
    · simp only [reachable, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro (⟨B, hB, hp⟩ | hp)
        · rcases (ih_take B).mp hp with ⟨bs, hbs, happ⟩
          exact ⟨some B :: bs, ⟨hB, hbs⟩, happ⟩
        · rcases ih_skip.mp hp with ⟨bs, hbs, happ⟩
          exact ⟨none :: bs, ⟨rfl, hbs⟩, happ⟩
      · rintro ⟨cs, hval, happ⟩
        cases cs with
        | nil => exact False.elim hval
        | cons b bs =>
          cases b with
          | none => exact Or.inr (ih_skip.mpr ⟨bs, hval.2, happ⟩)
          | some B => exact Or.inl ⟨B, hval.1, (ih_take B).mpr ⟨bs, hval.2, happ⟩⟩

end OMA.S_mo_266241

theorem OMA.solution : type_of% @OMA.S_mo_266241.main := by
  intro V _ U groups _
  dsimp only
  constructor
  · intro n
    simp only [Finset.mem_image, Finset.mem_filter, OMA.S_mo_266241.mem_reachable_iff]
    constructor
    · rintro ⟨p, ⟨⟨cs, hval, happ⟩, hp1⟩, hp2⟩
      refine ⟨cs, hval, ?_⟩
      ext <;> simp [happ, hp1, hp2]
    · rintro ⟨cs, hval, happ⟩
      refine ⟨(U, n), ⟨⟨cs, hval, happ⟩, rfl⟩, rfl⟩
  · intro n
    simp only [Finset.mem_image, OMA.S_mo_266241.mem_reachable_iff]
    constructor
    · rintro ⟨p, ⟨cs, hval, happ⟩, hp⟩
      exact ⟨cs, hval, by rw [happ, hp]⟩
    · rintro ⟨cs, hval, happ⟩
      exact ⟨_, ⟨cs, hval, rfl⟩, happ⟩
