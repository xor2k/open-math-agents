import OMAStatements.S_mo_462317

theorem OMA.solution : type_of% @OMA.S_mo_462317.main := by
  constructor
  · intro L _ _ a b c hab hsup
    calc
      a = a ⊓ (b ⊔ c) := (inf_eq_left.mpr hsup).symm
      _ = (a ⊓ b) ⊔ (a ⊓ c) := inf_sup_left a b c
      _ = a ⊓ c := by rw [hab, bot_sup_eq]
      _ ≤ c := inf_le_right
  · intro a b c hab
    have dvd_c (h : a ∣ b * c) : a ∣ c :=
      Int.dvd_of_dvd_mul_right_of_gcd_one h hab
    refine ⟨?_, dvd_c⟩
    constructor
    · intro h
      exact (dvd_c h).trans (Int.dvd_lcm_right b c)
    · intro h
      exact h.trans (Int.lcm_dvd_mul b c)
