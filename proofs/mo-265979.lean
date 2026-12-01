import OMAStatements.S_mo_265979

open scoped BigOperators
open OMA.S_mo_265979

theorem OMA.solution : type_of% @OMA.S_mo_265979.main := by
  intro V R _ _ _ A n i j
  induction n generalizing j with
  | zero =>
      rw [pow_zero, Matrix.one_apply]
      change (if i = j then 1 else 0 : R) =
        ∑ _ : PUnit, (if i = j then 1 else 0 : R)
      simp
  | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      change (∑ k : V, (A ^ n) i k * A k j) =
        ∑ p : Prefixes V n × V, walkWeight A n i p.2 p.1 * A p.2 j
      rw [Fintype.sum_prod_type_right]
      simp only [ih, Finset.sum_mul]
