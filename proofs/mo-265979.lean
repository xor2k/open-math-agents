import OMAStatements.S_mo_265979

open OMA.S_mo_265979

theorem OMA.solution : type_of% @OMA.S_mo_265979.main := by
  intro V R _ _ _ A n i j
  induction n generalizing i j with
  | zero =>
    have h0 : (∑ p : Prefixes V 0, walkWeight A 0 i j p) =
        ∑ _ : PUnit, (if i = j then (1 : R) else 0) :=
      Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
    rw [pow_zero, Matrix.one_apply, h0, Fintype.sum_unique]
  | succ n ih =>
    have hs : (∑ p : Prefixes V (n + 1), walkWeight A (n + 1) i j p) =
        ∑ p : Prefixes V n × V, walkWeight A n i p.2 p.1 * A p.2 j :=
      Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
    rw [pow_succ, Matrix.mul_apply, hs, Fintype.sum_prod_type_right]
    simp_rw [ih, Finset.sum_mul]
