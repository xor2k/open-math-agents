import OMAStatements.S_mo_239166

open OMA.S_mo_239166

theorem OMA.solution : type_of% @OMA.S_mo_239166.main := by
  intro a
  have h : Nat.divisors 6 = ({1, 2, 3, 6} : Finset ℕ) := by
    decide
  norm_num [h, Finset.sum_range_succ, Finset.sum_insert] <;> ring
