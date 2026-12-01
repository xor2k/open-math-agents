import OMAStatements.S_mo_419368

open OMA.S_mo_419368 in
theorem OMA.solution : type_of% @OMA.S_mo_419368.main := by
  intro d
  have hcard : (Fintype.card (Finset (Fin d)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcode : Function.Injective (fun A : Finset (Fin d) => 1 + c d A) := by
    intro A B h
    apply (Fintype.equivFin (Finset (Fin d))).injective
    apply Fin.ext
    apply Nat.cast_injective (R := ℝ)
    exact (div_left_inj' hcard).mp (add_left_cancel h)
  have hmargin (A : Finset (Fin d)) : 1 ≤ 1 + c d A := by
    apply le_add_of_nonneg_right
    unfold c
    positivity
  refine ⟨F d, fun p => f d (Function.invFun (fun A => 1 + c d A) |p.2|), ?_, ?_⟩
  · intro A _
    refine ⟨f d A, ⟨A, rfl⟩, ?_⟩
    intro x _
    constructor
    · intro hx
      simpa [f, hx] using hmargin A
    · intro hx
      simpa [f, hx] using neg_le_neg (hmargin A)
  · rintro _ ⟨A, rfl⟩ x
    have habs : |f d A x| = 1 + c d A := by
      have hnonneg : 0 ≤ 1 + c d A := zero_le_one.trans (hmargin A)
      unfold f
      split_ifs
      · rw [one_mul, abs_of_nonneg hnonneg]
      · rw [neg_one_mul, abs_neg, abs_of_nonneg hnonneg]
    change f d (Function.invFun (fun A => 1 + c d A) |f d A x|) = f d A
    rw [habs, Function.leftInverse_invFun hcode A]
