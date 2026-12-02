import OMAStatements.S_mo_253149

open LaurentPolynomial

/-- Clearing denominators in a unit and its inverse gives polynomial factors of a power of `X`. -/
private theorem laurent_unit_eq_monomial {f : LaurentPolynomial ℂ} (hf : IsUnit f) :
    ∃ (a : ℂ) (k : ℤ), a ≠ 0 ∧ f = C a * T k := by
  obtain ⟨g, hfg⟩ := hf.exists_right_inv
  obtain ⟨m, p, hp⟩ := exists_T_pow f
  obtain ⟨n, q, hq⟩ := exists_T_pow g
  have hpq : p * q = Polynomial.X ^ (m + n) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, Nat.cast_add, T_add]
    calc
      (f * T m) * (g * T n) = (f * g) * (T m * T n) := by ac_rfl
      _ = T m * T n := by rw [hfg, one_mul]
  have hdiv : p ∣ (Polynomial.X : Polynomial ℂ) ^ (m + n) := ⟨q, hpq.symm⟩
  obtain ⟨k, _, hk⟩ := (dvd_prime_pow Polynomial.prime_X (m + n)).mp hdiv
  obtain ⟨u, hu⟩ := hk.symm
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hmonomial : C a * T (k : ℤ) = f * T (m : ℤ) := by
    rw [← hp, ← hu, ← hau]
    simp only [map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, mul_comm]
  refine ⟨a, (k : ℤ) - m, ha.ne_zero, ?_⟩
  have h := congrArg (fun w : LaurentPolynomial ℂ => w * T (-(m : ℤ))) hmonomial
  simpa [sub_eq_add_neg] using h.symm

theorem OMA.solution : type_of% @OMA.S_mo_253149.main := by
  constructor
  · refine ⟨T 1, isUnit_T 1, ?_⟩
    intro c h
    have hcoeff := congrArg (fun f : LaurentPolynomial ℂ => f.coeff 1) h
    simp at hcoeff
  · intro f hf
    rintro ⟨c, hc, hinvert⟩
    obtain ⟨a, k, ha, rfl⟩ := laurent_unit_eq_monomial hf
    have hdegree := congrArg LaurentPolynomial.degree hinvert
    rw [map_mul, invert_C, invert_T, ← mul_assoc, ← map_mul,
      degree_C_mul_T _ _ ha, degree_C_mul_T _ _ (mul_ne_zero hc ha)] at hdegree
    have hexponent : -k = k := WithBot.coe_injective hdegree
    have hk : k = 0 := by omega
    exact ⟨a, ha, by simp [hk]⟩
