import OMAStatements.S_mo_244317

theorem OMA.solution : type_of% @OMA.S_mo_244317.main := by
  intro p y hp hp8 hmod a ha
  let _ : Fact p.Prime := ⟨hp⟩
  have hp4 : p % 4 = 1 := by omega
  have hp2 : p ≠ 2 := by omega
  revert ha
  refine Nat.prime_composite_induction
    (motive := fun n => n < y → IsSquare (n : ZMod p)) ?_ ?_ ?_ ?_ a
  · intro _
    simp
  · intro _
    simp
  · intro r hr hry
    by_cases hr2 : r = 2
    · subst r
      simpa using (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inl hp8)
    · let _ : Fact r.Prime := ⟨hr⟩
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hr2).2
      rw [← ZMod.natCast_mod p r, hmod r hr hr2 hry, Nat.cast_one]
      exact IsSquare.one
  · intro b hb ihb c hc ihc hbc
    have hpos : 0 < b * c := Nat.mul_pos (by omega) (by omega)
    have hby : b < y := (Nat.le_of_dvd hpos (dvd_mul_right b c)).trans_lt hbc
    have hcy : c < y := (Nat.le_of_dvd hpos (dvd_mul_left c b)).trans_lt hbc
    simpa only [Nat.cast_mul] using (ihb hby).mul (ihc hcy)
