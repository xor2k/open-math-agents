import OMAStatements.S_mo_16533

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16533.main) := by
  rintro ⟨N, hN⟩
  obtain ⟨p, _, hnoRoot, hcoeff⟩ := hN (max N 1) (le_max_left N 1)
  have hpos : 0 < p.natDegree :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right N 1).trans (Polynomial.le_natDegree_of_ne_zero hcoeff))
  obtain ⟨z, hz⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp hpos)
  exact hnoRoot z hz
