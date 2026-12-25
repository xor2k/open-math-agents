import OMAStatements.S_mo_452188

/-!
Source: https://mathoverflow.net/questions/452188
Credit: @Kay0k1

Cyclic order-two stabilizer at odd coefficients. The periodic cochain model with trivial rational coefficients is exact in positive degrees, while the rational representation ring has a nonzero dimension-zero idempotent. This isolates a rank obstruction for BC₂, conditional on geometric comparisons and convergence.
-/

open OMA.S_mo_452188

theorem OMA.solution : type_of% @OMA.S_mo_452188.main := by
  constructor
  · intro n x
    by_cases h : Even n
    · simp [differential, Nat.even_add_one, h, eq_comm]
    · have h' : Even (n+1) := Nat.even_add_one.mpr h
      constructor
      · intro _
        exact ⟨x/2, by simp [differential, h]; ring⟩
      · intro _
        simp [differential, h']
  · refine ⟨(1/2, -1/2), ?_, ?_, ?_⟩
    · intro h
      have := congrArg Prod.fst h
      norm_num at this
    · norm_num [tensorRep]
    · rintro ⟨a,b⟩
      simp only [tensorRep, Prod.mk.injEq]
      constructor
      · intro h
        constructor <;> linarith
      · rintro ⟨h, _⟩
        linarith
