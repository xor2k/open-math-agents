import OMAStatements.S_mo_498723

theorem OMA.solution : type_of% @OMA.S_mo_498723.main := by
  intro R zero strict irrefl sign
  apply Set.ext
  intro x
  change (¬ (x ≠ zero)) ↔ (¬ strict x zero) ∧ (¬ strict zero x)
  constructor
  · intro hnn
    constructor <;> intro h <;> apply hnn <;> intro heq <;> subst x <;> exact irrefl zero h
  · intro h hne
    exact (sign x hne).elim h.2 h.1
