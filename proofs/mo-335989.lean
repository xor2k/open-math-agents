import OMAStatements.S_mo_335989

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_335989.main := by
  intro L K blocks hb x hx
  have hsum (i : Fin L) : 0 < ∑ j ∈ blocks i, x j :=
    Finset.sum_pos (fun j _ => hx j) (hb i)
  rw [Finset.filter_true_of_mem (fun i _ => (hsum i).ne')]
  exact Fintype.card_fin L
