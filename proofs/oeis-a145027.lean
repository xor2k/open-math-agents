import OMAStatements.S_oeis_a145027

open OMA.S_oeis_a145027

theorem OMA.solution : type_of% @OMA.S_oeis_a145027.main := by
  intro recurrence n hn
  let P (m : ℕ) : Prop := (a m : ℤ) = A000382 (m + 2) - A000382 (m + 1)
  have consecutive (k : ℕ) : P (k + 4) ∧ P (k + 5) ∧ P (k + 6) := by
    induction k with
    | zero =>
        change P 4 ∧ P 5 ∧ P 6
        dsimp only [P]
        decide
    | succ k ih =>
        change P (k + 5) ∧ P (k + 6) ∧ P (k + 7)
        refine ⟨ih.2.1, ih.2.2, ?_⟩
        change (a (k + 7) : ℤ) = A000382 (k + 9) - A000382 (k + 8)
        change
          ((a (k + 4) : ℤ) = A000382 (k + 6) - A000382 (k + 5)) ∧
          ((a (k + 5) : ℤ) = A000382 (k + 7) - A000382 (k + 6)) ∧
          ((a (k + 6) : ℤ) = A000382 (k + 8) - A000382 (k + 7)) at ih
        have ha : a (k + 7) = a (k + 6) + a (k + 5) + a (k + 4) := by
          change a ((k + 3) + 4) = a ((k + 3) + 3) + a ((k + 3) + 2) + a ((k + 3) + 1)
          rw [a]
        have haInt : (a (k + 7) : ℤ) = (a (k + 6) : ℤ) + (a (k + 5) : ℤ) + (a (k + 4) : ℤ) := by
          exact_mod_cast ha
        have h9 : A000382 (k + 9) =
            A000382 (k + 8) + A000382 (k + 7) + A000382 (k + 6) - 2 :=
          recurrence (k + 9) (by omega)
        have h8 : A000382 (k + 8) =
            A000382 (k + 7) + A000382 (k + 6) + A000382 (k + 5) - 2 :=
          recurrence (k + 8) (by omega)
        linarith only [haInt, h9, h8, ih.1, ih.2.1, ih.2.2]
  change P n
  have result : P (n - 4 + 4) := (consecutive (n - 4)).1
  rwa [show n - 4 + 4 = n by omega] at result
