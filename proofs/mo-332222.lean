import OMAStatements.S_mo_332222
open OMA.S_mo_332222

theorem OMA.solution : type_of% @OMA.S_mo_332222.main := by
  intro K _ H2 _ _ cl h
  by_contra hc
  have hp : 0 < ringChar K := Nat.pos_of_ne_zero hc
  have hcl : cl (ringChar K : ℤ) = 0 := by
    calc
      cl (ringChar K : ℤ) = ringChar K • cl 1 := by
        simpa using cl.map_nsmul (ringChar K) (1 : ℤ)
      _ = ((ringChar K : ℕ) : K) • cl 1 := by rw [Nat.cast_smul_eq_nsmul]
      _ = 0 := by rw [CharP.cast_eq_zero K (ringChar K), zero_smul]
  exact zero_ne_one ((h (ringChar K) hp).injective
    (show (0 : K) • cl (ringChar K : ℤ) = (1 : K) • cl (ringChar K : ℤ) by
      simp [hcl]))
