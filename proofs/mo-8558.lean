import OMAStatements.S_mo_8558

namespace OMA.Proof_mo_8558

open PowerSeries

private abbrev PS := PowerSeries ℝ
private noncomputable abbrev deriv := PowerSeries.derivative ℝ

/-- The coefficient change of variables on a monomial under \(P = X/Q\). -/
private lemma coeff_subst_monomial (Q : PS) (hQ : constantCoeff Q = 1) (n j : ℕ) :
    coeff n ((X * Q⁻¹) ^ j * (deriv (X * Q⁻¹) * Q ^ (n + 1))) = if j = n then 1 else 0 := by
  have huv : Q⁻¹ * Q = 1 := PowerSeries.inv_mul_cancel Q (by simp [hQ])
  rcases le_or_gt j n with hj | hj
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hfactor :
        (X * Q⁻¹) ^ j * (deriv (X * Q⁻¹) * Q ^ (j + d + 1)) =
          X ^ j * (deriv (X * Q⁻¹) * Q ^ (d + 1)) := by
      rw [show j + d + 1 = j + (d + 1) by omega, pow_add, mul_pow]
      calc
        _ = X ^ j * (deriv (X * Q⁻¹) * Q ^ (d + 1)) * (Q⁻¹ * Q) ^ j := by
          rw [mul_pow]
          ring
        _ = _ := by simp [huv]
    rw [hfactor, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left]
    cases d with
    | zero =>
      simp [coeff_zero_eq_constantCoeff, Derivation.leibniz, hQ, smul_eq_mul]
    | succ d =>
      have hD : deriv (X * Q⁻¹) * Q ^ 2 = Q - X * deriv Q := by
        simp only [Derivation.leibniz, derivative_X, derivative_inv', smul_eq_mul]
        calc
          _ = Q * (Q⁻¹ * Q) - X * deriv Q * (Q⁻¹ * Q) ^ 2 := by ring
          _ = _ := by simp [huv]
      have hpow : deriv (X * Q⁻¹) * Q ^ (d + 1 + 1) = Q ^ (d + 1) - X * (Q ^ d * deriv Q) := by
        rw [show d + 1 + 1 = 2 + d by omega, pow_add, ← mul_assoc, hD, sub_mul, pow_succ]
        ring
      rw [if_neg (by omega), hpow, map_sub, coeff_succ_X_mul]
      have hc := coeff_derivative (Q ^ (d + 1)) d
      rw [derivative_pow, Nat.add_sub_cancel, mul_assoc] at hc
      have hcast : (↑(d + 1) : PS) = C (↑(d + 1) : ℝ) := by simp
      rw [hcast, coeff_C_mul] at hc
      have hne : (↑(d + 1) : ℝ) ≠ 0 := by positivity
      exact sub_eq_zero.mpr (mul_left_cancel₀ hne (by simpa [mul_comm] using hc.symm))
  · rw [mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (by omega), if_neg (by omega)]

/-- The factor \(P'Q^{n+1}\) makes coefficient extraction invariant under \(P = X/Q\). -/
private lemma coeff_subst_change (Q H : PS) (hQ : constantCoeff Q = 1) (n : ℕ) :
    coeff n (H.subst (X * Q⁻¹) * (deriv (X * Q⁻¹) * Q ^ (n + 1))) = coeff n H := by
  let P : PS := X * Q⁻¹
  let W := deriv P * Q ^ (n + 1)
  have hP : HasSubst P := HasSubst.of_constantCoeff_zero'
    (by simp only [P, map_mul, constantCoeff_X, zero_mul])
  let S : PS →ₐ[ℝ] PS := substAlgHom hP
  let T := mk (fun i ↦ coeff (i + (n + 1)) H)
  have hH : H = X ^ (n + 1) * T + (trunc (n + 1) H : PS) :=
    eq_X_pow_mul_shift_add_trunc _ _
  have htrunc : S (trunc (n + 1) H : PS) =
      ∑ j ∈ Finset.range (n + 1), C (coeff j H) * P ^ j := by
    change substAlgHom hP (trunc (n + 1) H : PS) = _
    rw [substAlgHom_coe, Polynomial.aeval_def, eval₂_trunc_eq_sum_range]
    rfl
  change coeff n (H.subst P * W) = _
  rw [← coe_substAlgHom hP]
  change coeff n (S H * W) = _
  conv_lhs => rw [hH]
  simp only [map_add, map_mul, map_pow, show S X = P from substAlgHom_X hP, htrunc, add_mul]
  have htail : coeff n (P ^ (n + 1) * S T * W) = 0 := by
    simp [P, mul_pow, mul_assoc, coeff_X_pow_mul']
  rw [htail, zero_add, Finset.sum_mul, map_sum]
  simp_rw [mul_assoc, coeff_C_mul]
  change ∑ j ∈ Finset.range (n + 1), coeff j H *
    coeff n ((X * Q⁻¹) ^ j * (deriv (X * Q⁻¹) * Q ^ (n + 1))) = coeff n H
  simp_rw [coeff_subst_monomial Q hQ, mul_ite, mul_one, mul_zero]
  simp

private lemma coeff_binomial (k m : ℕ) :
    coeff k ((1 + X : PS) ^ m) = (m.choose k : ℝ) := by
  have h := Polynomial.coeff_one_add_X_pow ℝ m k
  rw [← Polynomial.coeff_coe, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X] at h
  exact h

private lemma coeff_moment (a : ℝ) (k : ℕ) :
    coeff k ((1 + X : PS) ^ (2 * k) * (1 + C a * X) ^ (k + 1)) =
      OMA.S_mo_8558.moment a k * (k + 1) := by
  have hbin (m j : ℕ) : coeff j ((1 + C a * X : PS) ^ m) = (m.choose j : ℝ) * a ^ j := by
    have h := coeff_rescale ((1 + X : PS) ^ m) a j
    rw [map_pow, map_add, map_one, rescale_X, coeff_binomial] at h
    exact h.trans (mul_comm _ _)
  unfold OMA.S_mo_8558.moment
  rw [div_mul_cancel₀ _ (by positivity), mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [hbin, coeff_binomial]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private lemma subst_cancel {P U : PS} (R : PS) (hP : HasSubst P) (hU : HasSubst U)
    (hUP : U.subst P = (X : PS)) : PowerSeries.subst P (R.subst U : PS) = R := by
  calc
    _ = R.subst (U.subst P : PS) :=
      subst_comp_subst_apply (R := ℝ) (S := ℝ) (T := ℝ) (υ := Unit) hU hP R
    _ = R := (congrArg (fun t : PS ↦ R.subst t) hUP).trans (X_subst R)

/-- The transformation \(F = U/(1+U)\) gives \(U = X(1+U)^2(1+aU)\). -/
private lemma exists_moment_series (a : ℝ) :
    ∃ G : PS, G * (1-X * G) ^ 2 = 1-X * G + C a * (X * G) ∧
      ∀ k, coeff k G = OMA.S_mo_8558.moment a k := by
  let A : PS := 1 + X
  let B : PS := 1 + C a * X
  let Q := A ^ 2 * B
  let P : PS := X * Q⁻¹
  let V := A⁻¹
  let R : PS := X * V
  have hQ : constantCoeff Q = 1 := by simp [Q, A, B]
  have hA : constantCoeff A = 1 := by simp [A]
  have hP : constantCoeff P = 0 := by simp only [P, map_mul, constantCoeff_X, zero_mul]
  have hPsub : HasSubst P := HasSubst.of_constantCoeff_zero' hP
  have hP1 : IsUnit (coeff 1 P) := by
    simp [P, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, hQ]
  let U := P.substInvOfIsUnit hP1
  have hU : constantCoeff U = 0 := constantCoeff_substInvOfIsUnit P hP1
  have hUsub : HasSubst U := HasSubst.of_constantCoeff_zero' hU
  have hPU : P.subst U = X := subst_substInvOfIsUnit_right P hP hP1
  have hUP : U.subst P = X := subst_substInvOfIsUnit_left P hP hP1
  let F : PS := R.subst U
  have hFP : F.subst P = R := subst_cancel R hPsub hUsub hUP
  have hF : constantCoeff F = 0 := by
    change constantCoeff (R.subst U) = 0
    have hR : constantCoeff R = 0 := by
      simp only [R, map_mul, constantCoeff_X, zero_mul]
    exact constantCoeff_subst_eq_zero hU R hR
  let G : PS := mk (fun k ↦ coeff (k + 1) F)
  have hFG : F = X * G := by
    simpa only [hF, map_zero, add_zero] using eq_X_mul_shift_add_const F
  have hVA : V * A = 1 := PowerSeries.inv_mul_cancel A (by simp [hA])
  have hRV : 1 - R = V := by
    change 1 - X * V = V
    linear_combination -hVA
  have hRB : 1 - R + C a * R = V * B := by
    rw [hRV]
    dsimp [R, B]
    ring
  have hPQ : P * Q = X := by
    rw [show P = X * Q⁻¹ by rfl, mul_assoc, PowerSeries.inv_mul_cancel Q (by simp [hQ]), mul_one]
  have hModel : R * (1-R) ^ 2 = P * (1-R + C a * R) := by
    rw [hRB, hRV]
    apply mul_right_cancel₀ (show Q ≠ 0 from fun h ↦ by simp [h, map_zero] at hQ)
    calc
      (R * V ^ 2) * Q = X * (V * B) * (V * A) ^ 2 := by
        dsimp [R, Q]
        ring
      _ = (P * (V * B)) * Q := by
        rw [hVA, one_pow, mul_one, ← hPQ]
        ring
  refine ⟨G, ?_, ?_⟩
  · have hh := congrArg (substAlgHom hUsub : PS →ₐ[ℝ] PS) hModel
    have hC : substAlgHom hUsub (C a) = C a := by
      rw [coe_substAlgHom, subst_C]
      rfl
    simp only [map_mul, map_pow, map_sub, map_add, map_one, hC] at hh
    simp only [coe_substAlgHom] at hh
    change F * (1 - F) ^ 2 = P.subst U * (1 - F + C a * F) at hh
    rw [hPU, hFG] at hh
    apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
    rwa [← mul_assoc]
  · intro k
    have hDR : deriv R = V ^ 2 := by
      change deriv (X * A⁻¹) = V ^ 2
      simp only [Derivation.leibniz, derivative_X, derivative_inv', smul_eq_mul, mul_one]
      change X * (-V ^ 2 * deriv A) + V = V ^ 2
      have hDA : deriv A = 1 := by simp [A]
      rw [hDA]
      linear_combination -V * hVA
    have hweight : deriv R * Q ^ (k + 1) = A ^ (2 * k) * B ^ (k + 1) := by
      rw [hDR, show Q = A ^ 2 * B by rfl, mul_pow, ← pow_mul,
        show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
      calc
        _ = (V * A) ^ 2 * (A ^ (2 * k) * B ^ (k + 1)) := by
          rw [mul_pow]
          ring
        _ = _ := by simp [hVA]
    have hc := coeff_subst_change Q (deriv F) hQ k
    change coeff k ((deriv F).subst P * (deriv P * Q ^ (k + 1))) = _ at hc
    rw [← mul_assoc, ← derivative_subst hPsub, hFP, hweight, coeff_moment,
      coeff_derivative, hFG, coeff_succ_X_mul] at hc
    exact (mul_right_cancel₀ (by positivity : (k + 1 : ℝ) ≠ 0) hc).symm

private lemma moment_series_unique (a : ℝ) (G H : PS)
    (hG : G * (1-X * G) ^ 2 = 1-X * G + C a * (X * G))
    (hH : H * (1-X * H) ^ 2 = 1-X * H + C a * (X * H)) : G = H := by
  let L : PS := 1 - 2 * X * (G + H) + X ^ 2 * (G ^ 2 + G * H + H ^ 2) + X - C a * X
  have hL : constantCoeff L = 1 := by
    simp only [L, map_add, map_sub, map_mul, map_pow, map_one, constantCoeff_X, zero_mul,
      mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, add_zero]
  have hfactor : (G-H) * L = 0 := by
    dsimp [L]
    linear_combination hG - hH
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (fun h ↦ by
    simp [h, map_zero] at hL))

end OMA.Proof_mo_8558

open PowerSeries OMA.Proof_mo_8558

theorem OMA.solution : type_of% @OMA.S_mo_8558.main := by
  intro a G
  obtain ⟨H, hH, hcoeff⟩ := exists_moment_series a
  constructor
  · intro hG
    rw [moment_series_unique a G H hG hH]
    exact hcoeff
  · intro hG
    have h : G = H := PowerSeries.ext fun k ↦ (hG k).trans (hcoeff k).symm
    rwa [h]
