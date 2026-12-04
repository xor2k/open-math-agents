import OMAStatements.S_mo_358971

open OMA.S_mo_358971

theorem OMA.solution : type_of% @OMA.S_mo_358971.main := by
  intro E instE side A instA p q geom hne hgeom e
  have hpair (i j : Fin 4) (hij : i ≠ j) :
      2 * sign i j = ends i j 0 - ends i j 1 + ends i j 2 - ends i j 3 := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hsum :
      2 * (∑ a, sign (p e a) (q e a)) =
        ∑ a, (ends (p e a) (q e a) 0 - ends (p e a) (q e a) 1 +
          ends (p e a) (q e a) 2 - ends (p e a) (q e a) 3) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => hpair (p e a) (q e a) (hne e a))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [hgeom e 0, hgeom e 1, hgeom e 2, hgeom e 3]
  omega
