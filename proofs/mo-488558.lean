import OMAStatements.S_mo_488558

/-!
Source: https://mathoverflow.net/questions/488558
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Existence by classical epsilon; non-naturality by the negation automorphism of Bool and the
constantly true predicate.
-/

open OMA.S_mo_488558

theorem OMA.solution : type_of% @OMA.S_mo_488558.main := by
  refine ⟨⟨fun α _ P => Classical.epsilon P,
    fun α _ P x hx => Classical.epsilon_spec ⟨x, hx⟩⟩, ?_⟩
  intro ε h
  have h2 : Equiv.boolNot (ε Bool (fun _ => True)) = ε Bool (fun _ => True) :=
    h Bool Bool Equiv.boolNot (fun _ => True)
  have key : ∀ b : Bool, Equiv.boolNot b ≠ b := by decide
  exact key _ h2
