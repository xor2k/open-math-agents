import OMAStatements.S_mo_431170

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  constructor
  · rintro ⟨x, y, hxy⟩
    have ha : (Nat.gcd a b : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
    have hb : (Nat.gcd a b : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
    have hc : (Nat.gcd a b : ℤ) ∣ (c : ℤ) := by
      rw [← hxy]
      exact dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y)
    exact Int.natCast_dvd_natCast.mp hc
  · rintro ⟨k, hk⟩
    refine ⟨Nat.gcdA a b * k, Nat.gcdB a b * k, ?_⟩
    have hbez : (Nat.gcd a b : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := Nat.gcd_eq_gcd_ab a b
    calc
      (a : ℤ) * (Nat.gcdA a b * k) + (b : ℤ) * (Nat.gcdB a b * k)
          = (a * Nat.gcdA a b + b * Nat.gcdB a b) * k := by ring
      _ = (Nat.gcd a b : ℤ) * k := by rw [← hbez]
      _ = (c : ℤ) := by exact_mod_cast hk.symm
