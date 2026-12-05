import OMAStatements.S_mo_271382

open OMA.S_mo_271382

/-- In the truncated polynomial presentation of Adams's Theorem 7.2, a polynomial
representing a class in the target kernel also represents a class in the source kernel. -/
theorem OMA.solution : type_of% @OMA.S_mo_271382.main := by
  intro m n h y
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := reln (m + 2)) y.val
  have hy : trunc (Nat.le_add_right m 2) y.val = 0 := y.property
  rw [← hp] at hy
  change Ideal.Quotient.mk (reln m) p = 0 at hy
  refine ⟨⟨Ideal.Quotient.mk (reln n) p, hy⟩, ?_⟩
  exact Subtype.ext hp
