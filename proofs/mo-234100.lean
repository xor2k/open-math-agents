import OMAStatements.S_mo_234100

open OMA.S_mo_234100

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  letI : Fact (1 < p) := ⟨hp⟩
  refine ⟨?_, ZMod.natCast_self p, one_ne_zero⟩
  rintro B hB ⟨a, ha, hab, hz⟩
  have hap : a < p := lt_of_le_of_lt hab hB
  have ha0 : a = 0 := by
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hap, ZMod.val_zero]
      using congrArg (ZMod.val : ZMod p → ℕ) hz
  omega
