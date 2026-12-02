import OMAStatements.S_mo_339869

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_339869.main := by
  intro k _ p _ _
  dsimp only
  let P := MvPolynomial (Fin 3) (DualNumber k)
  set e : P := C DualNumber.eps with he_def
  have hp : Nat.Prime p := Fact.out
  refine ⟨?_, ?_, ?_, ?_⟩
  · let _ : CharP (DualNumber k) p :=
      charP_of_injective_algebraMap TrivSqZeroExt.inl_injective p
    let _ : CharP P p := charP_of_injective_ringHom (C_injective (Fin 3) (DualNumber k)) p
    have he : e * e = 0 := by
      simp [he_def, ← map_mul]
    have hep : e ^ p = 0 := pow_eq_zero_of_le hp.two_le (by simpa only [pow_two] using he)
    -- The correction is additive in each argument, and all terms quadratic in ε vanish.
    simp only [add_pow_char (p := p), mul_pow, hep, zero_mul, add_zero]
    simp only [mul_add, add_mul, ← mul_assoc, he, zero_mul]
    ring
  · simp [zero_pow hp.ne_zero]
  · simp
  · intro h
    have hm := add_left_cancel (by
      simpa only [add_comm (X (1 : Fin 3) : P) (X 0)] using h :
      X 0 + X 1 + e * X 0 * X 1 ^ p = X 0 + X 1 + e * X 1 * X 0 ^ p)
    have hmon (i j : Fin 3) :
        e * X i * X j ^ p =
          monomial (Finsupp.single i 1 + Finsupp.single j p) (DualNumber.eps : DualNumber k) := by
      rw [he_def, X, C_mul_monomial, X_pow_eq_monomial, monomial_mul, mul_one, mul_one]
    rw [hmon, hmon] at hm
    let d : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 p
    have hd : d ≠ Finsupp.single 1 1 + Finsupp.single 0 p := by
      intro h'
      have h0 := congrArg (fun m : Fin 3 →₀ ℕ => m 0) h'
      have h1 : 1 = p := by simpa [d, Finsupp.single_apply] using h0
      exact hp.ne_one h1.symm
    have hcoeff := congrArg (coeff d) hm
    have hd_eq : Finsupp.single 0 1 + Finsupp.single 1 p = d := rfl
    have he : (DualNumber.eps : DualNumber k) = 0 := by
      simpa only [coeff_monomial, if_pos hd_eq, if_neg (Ne.symm hd)] using hcoeff
    -- adapted from `eps_ne_zero` in proofs/mo-290518.lean.
    exact one_ne_zero (congrArg TrivSqZeroExt.snd he : (1 : k) = 0)
