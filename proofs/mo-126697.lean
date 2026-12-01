import OMAStatements.S_mo_126697

theorem OMA.solution : type_of% @OMA.S_mo_126697.main := by
  intro p hp ⟨f⟩
  have hp0 : (p : ZMod (p ^ 2)) = 0 := by
    simpa only [map_natCast, map_zero] using
      congrArg (fun x : ZMod p => f x) (ZMod.natCast_self p)
  have hdiv := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0
  have hlt : p < p ^ 2 := by
    simpa only [pow_two] using (lt_mul_self hp.one_lt)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hp.pos hdiv)
