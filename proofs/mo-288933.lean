import OMAStatements.S_mo_288933

open OMA.S_mo_288933

theorem OMA.solution : type_of% @OMA.S_mo_288933.main := by
  intro I E n hn
  -- Distinct binder names give distinct closed formulas of length five.
  let sentence : ℕ → S n := fun i =>
    ⟨Formula.all i (Formula.eq Term.zero Term.zero), by
      change (Formula.all i (Formula.eq Term.zero Term.zero)).free = ∅ ∧ 5 ≤ n
      exact ⟨by simp [Formula.free, Term.free], hn⟩⟩
  have sentence_injective : Function.Injective sentence := by
    intro i j h
    exact (Formula.all.inj (congrArg Subtype.val h)).1
  have no_count (d : ℕ) : ¬ Counts (S n) d := by
    rintro ⟨e⟩
    exact not_injective_infinite_finite (e ∘ sentence) (e.injective.comp sentence_injective)
  constructor
  · rintro ⟨x, a, d, _, hd, _, _⟩
    exact no_count d hd
  · rintro ⟨x, a, b, d, _, _, hd, _, _⟩
    exact no_count d hd
