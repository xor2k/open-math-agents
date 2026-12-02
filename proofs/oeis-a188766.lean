import OMAStatements.S_oeis_a188766
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a188766.main := by
  intro n
  unfold OMA.S_oeis_a188766.InSeq OMA.S_oeis_a188766.IsComposite
  generalize OMA.S_oeis_a188766.goldbachCount n = c
  constructor
  · rintro ⟨h, rfl | ⟨h1, h2⟩⟩
    · exact ⟨h, by omega, Nat.not_prime_one⟩
    · exact ⟨h, by omega, h2⟩
  · rintro ⟨h, h1, h2⟩
    refine ⟨h, ?_⟩
    by_cases hc : c = 1
    · exact Or.inl hc
    · exact Or.inr ⟨by omega, h2⟩
