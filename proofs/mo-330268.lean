import OMAStatements.S_mo_330268

open OMA.S_mo_330268

theorem OMA.solution : type_of% @OMA.S_mo_330268.main := by
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  letI : NeZero n := ⟨hn0⟩
  constructor
  · first
    | exact Polynomial.cyclotomic.irreducible_rat hn
    | exact?
  · first
    | exact Polynomial.natDegree_cyclotomic n ℚ
    | exact?
