import OMAStatements.S_mo_513971

open OMA.S_mo_513971

private theorem stableAfterThree (a b c d e f g h i : Bool) :
    Stable (iter 3 [[a, b, c], [d, e, f], [g, h, i]]) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases h <;> cases i <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_513971.main := by
  constructor
  · intro A
    exact stableAfterThree (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2)
      (A 2 0) (A 2 1) (A 2 2)
  · let A : Fin 3 → Fin 3 → Bool :=
      ![![false, true, false], ![true, false, true], ![true, true, false]]
    refine ⟨A, ?_⟩
    intro t ht₁ ht₂
    have ht : t = 1 ∨ t = 2 := by omega
    rcases ht with rfl | rfl <;> dsimp only [A] <;> decide +kernel
