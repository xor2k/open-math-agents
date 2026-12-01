import OMAStatements.S_mo_250313

open OMA.S_mo_250313

/-- At Hecke degree two, the length-two determinant segment contributes no factor
in the sole Drinfeld component, regardless of its center. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250313.main) := by
  intro h
  let two : ℂˣ := Units.mk0 2 (by norm_num)
  have admissible_singleton (a : ℂˣ) : admissible 2 2 {(2, a)} := by
    simp [admissible]
  have drinfeld_singleton (a : ℂˣ) (i : Fin (2 - 1)) :
      drinfeld 2 {(2, a)} i = 1 := by
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    have hlength : (2 : ℕ) ≠ i.val + 1 := by
      rw [hi]
      decide
    rw [drinfeld, Multiset.filter_singleton, if_neg hlength]
    simp
  have heq := h 2 (by decide) 2 {(2, 1)} {(2, two)}
    (admissible_singleton 1) (admissible_singleton two)
    (funext fun i => (drinfeld_singleton 1 i).trans (drinfeld_singleton two i).symm)
  have hcenters := congrArg (fun p : Seg => (p.2 : ℂ)) (Multiset.singleton_inj.mp heq)
  norm_num [two] at hcenters
