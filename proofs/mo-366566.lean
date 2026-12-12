import OMAStatements.S_mo_366566

open OMA.S_mo_366566

theorem OMA.solution : type_of% @OMA.S_mo_366566.main := by
  intro M zero succ lt hzero hsucc N P base step
  have hn : ∀ k, P (numeral zero succ k) := by
    intro k
    induction k with
    | zero => exact base
    | succ k ih => exact step _ ih
  induction N with
  | zero =>
    intro x hx
    exact (hzero x hx).elim
  | succ n ih =>
    intro x hx
    cases (hsucc x (numeral zero succ n)).mp hx with
    | inl h => exact ih x h
    | inr h => exact h.symm ▸ hn n
