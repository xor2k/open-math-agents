import OMAStatements.S_mo_65664

theorem OMA.solution : type_of% @OMA.S_mo_65664.main := by
  intro n
  constructor
  · intro hn
    -- adapted from `OMA.A064873Proof.ex4` in proofs/oeis-a064873.lean
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n.toNat
    refine ⟨(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ), ?_⟩
    have h' := congrArg (fun k : ℕ => (k : ℤ)) h
    simpa [Int.toNat_of_nonneg hn] using h'.symm
  · rintro ⟨a, b, c, d, rfl⟩
    positivity
