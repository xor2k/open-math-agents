import OMAStatements.S_mo_265360

open OMA.S_mo_265360

theorem OMA.solution : type_of% @OMA.S_mo_265360.main := by
  intro q a x _ hcop hlt
  constructor
  · intro h
    have hmul : q ∣ a * x := Nat.dvd_of_mod_eq_zero h
    have hqx : q ∣ x := by
      have hqa : Nat.Coprime q a := hcop.symm
      first
      | exact hqa.dvd_of_dvd_mul_left hmul
      | exact hqa.dvd_of_dvd_mul_right hmul
      | exact?
    simpa [Nat.mod_eq_of_lt hlt] using Nat.mod_eq_zero_of_dvd hqx
  · rintro rfl
    simp
