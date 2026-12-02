import OMAStatements.S_mo_385215

/-!
Macdonald's conjugation identity, in the power-sum coefficients of Haiman's
constant-term formula. The rescaling of the generating series in Macdonald,
*Symmetric Functions and Hall Polynomials*, VI.3, Example 2, acts on these
coefficients by powers of `-t` indexed by weighted degree.
-/

open scoped BigOperators

namespace OMA.S_mo_385215

private lemma parameter_ne_zero (j : Fin 2) : parameter j ≠ 0 := by
  intro h
  apply MvPolynomial.X_ne_zero (R := ℚ) j
  apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) Parameters
  simpa only [parameter, map_zero] using h

private lemma one_sub_parameter_pow_ne_zero (j : Fin 2) (i : ℕ) :
    1 - parameter j ^ (i + 1) ≠ 0 := by
  intro h
  have hpoly : 1 - (MvPolynomial.X j : MvPolynomial (Fin 2) ℚ) ^ (i + 1) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) Parameters
    simpa only [parameter, map_sub, map_pow, map_one, map_zero] using h
  have hconst := congrArg (MvPolynomial.constantCoeff (σ := Fin 2) (R := ℚ)) hpoly
  simp only [map_sub, map_one, map_pow, map_zero, MvPolynomial.constantCoeff_X,
    zero_pow (Nat.succ_ne_zero i), sub_zero, one_ne_zero] at hconst

private lemma sign_squared (i : ℕ) : (-1 : Parameters) ^ i * (-1) ^ i = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

private lemma powerFactor_swap (i : ℕ) :
    powerFactor t q i * powerFactor q t i = 1 := by
  have hq : 1 - q ^ (i + 1) ≠ 0 := one_sub_parameter_pow_ne_zero 0 i
  have ht : 1 - t ^ (i + 1) ≠ 0 := one_sub_parameter_pow_ne_zero 1 i
  simp only [powerFactor]
  calc
    _ = ((-1 : Parameters) ^ i * (-1) ^ i) *
        (((1 - t ^ (i + 1)) / (1 - q ^ (i + 1))) *
          ((1 - q ^ (i + 1)) / (1 - t ^ (i + 1)))) := by ring
    _ = 1 := by
      rw [sign_squared, one_mul]
      field_simp [hq, ht]

private lemma scaled_shift (i : ℕ) :
    (powerFactor q t i * (-t) ^ (i + 1)) * shiftParameter t⁻¹ i =
      shiftParameter q i := by
  have hscale : powerFactor q t i * (-t) ^ (i + 1) =
      (q ^ (i + 1) - 1) * t ^ (i + 1) / (1 - t ^ (i + 1)) := by
    rw [powerFactor, show -t = (-1 : Parameters) * t by simp,
      mul_pow, pow_succ (-1 : Parameters) i]
    calc
      _ = ((-1 : Parameters) ^ i * (-1) ^ i) *
          ((q ^ (i + 1) - 1) * t ^ (i + 1) / (1 - t ^ (i + 1))) := by ring
      _ = _ := by rw [sign_squared, one_mul]
  have ht : 1 - t ^ (i + 1) ≠ 0 := one_sub_parameter_pow_ne_zero 1 i
  have ht' : t ^ (i + 1) ≠ 0 := pow_ne_zero _ (parameter_ne_zero 1)
  simp only [hscale, shiftParameter, inv_pow]
  field_simp [ht, ht']

private lemma scaled_exponential (i : ℕ) :
    (powerFactor q t i * (-t) ^ (i + 1)) * exponentialParameter t i =
      exponentialParameter q⁻¹ i := by
  have hexp (x : Parameters) :
      exponentialParameter x i =
        -(shiftParameter x⁻¹ i / ((i + 1 : ℕ) : Parameters)) := by
    rw [exponentialParameter, shiftParameter, ← neg_div, neg_sub]
  rw [hexp t, hexp q⁻¹, inv_inv, mul_neg, ← mul_div_assoc, scaled_shift]

private lemma scaled_factor (i a b c : ℕ) (hab : b ≤ a) :
    powerFactor q t i ^ (a - b + c) *
        (((a.choose b : Parameters) * shiftParameter q i ^ b) *
          (exponentialParameter t i ^ c / (c.factorial : Parameters))) *
        (-t) ^ ((i + 1) * c) =
      powerFactor q t i ^ a *
        (((a.choose b : Parameters) * shiftParameter t⁻¹ i ^ b) *
          (exponentialParameter q⁻¹ i ^ c / (c.factorial : Parameters))) *
        (-t) ^ ((i + 1) * b) := by
  have hpow :
      powerFactor q t i ^ a = powerFactor q t i ^ (a - b) * powerFactor q t i ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  calc
    _ = powerFactor q t i ^ (a - b) * ((a.choose b : Parameters) * shiftParameter q i ^ b) *
        (((powerFactor q t i * (-t) ^ (i + 1)) * exponentialParameter t i) ^ c /
          (c.factorial : Parameters)) := by
      rw [pow_add, pow_mul (-t) (i + 1) c]
      simp only [mul_pow, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [scaled_exponential, ← scaled_shift i, hpow, pow_mul (-t) (i + 1) b]
      simp only [mul_pow, div_eq_mul_inv]
      ring

private lemma coefficient_intertwines {N : ℕ} (a b c : Exponents N)
    (hab : ∀ i, b i ≤ a i) (hdeg : degree b = degree c) :
    monomialFactor (powerFactor q t) (fun i => a i - b i + c i) *
        (shiftCoefficient q a b * exponentialCoefficient t c) =
      monomialFactor (powerFactor q t) a *
        (shiftCoefficient t⁻¹ a b * exponentialCoefficient q⁻¹ c) := by
  apply mul_right_cancel₀ (pow_ne_zero (degree c) (neg_ne_zero.mpr (parameter_ne_zero 1)))
  conv_rhs => rw [← hdeg]
  simp only [monomialFactor, shiftCoefficient, exponentialCoefficient, degree,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => scaled_factor i.val (a i) (b i) (c i) (hab i)

private lemma E_single {N : ℕ} (x y : Parameters) (a : Exponents N) (k : Parameters) :
    E x y (Finsupp.single a k) = k • basisAction x y a := by
  simp only [E, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply]

private lemma omega_single {N : ℕ} (x y : Parameters) (a : Exponents N) (k : Parameters) :
    omega x y (Finsupp.single a k) =
      Finsupp.single a (k * monomialFactor (powerFactor x y) a) := by
  simp only [omega, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    Finsupp.smul_single, smul_eq_mul]

private lemma omega_basisTerm {N : ℕ} (a b c : Exponents N) :
    omega q t (basisTerm q t a b c) =
      monomialFactor (powerFactor q t) a • basisTerm t⁻¹ q⁻¹ a b c := by
  classical
  by_cases h : (∀ i, b i ≤ a i) ∧ degree b = degree c
  · simp only [basisTerm, if_pos h, omega_single, Finsupp.smul_single, smul_eq_mul]
    rw [mul_comm (shiftCoefficient q a b * exponentialCoefficient t c),
      coefficient_intertwines a b c h.1 h.2]
  · simp only [basisTerm, if_neg h, map_zero, smul_zero]

private lemma omega_basisAction {N : ℕ} (a : Exponents N) :
    omega q t (basisAction q t a) =
      monomialFactor (powerFactor q t) a • basisAction t⁻¹ q⁻¹ a := by
  classical
  simp only [basisAction, map_sum, Finset.smul_sum, omega_basisTerm]

private lemma omega_comp_E (N : ℕ) :
    (omega q t : SymmetricForms N →ₗ[Parameters] SymmetricForms N).comp (E q t) =
      (E t⁻¹ q⁻¹).comp (omega q t) := by
  apply Finsupp.lhom_ext
  intro a k
  simp only [LinearMap.comp_apply, E_single, map_smul, omega_basisAction, omega_single, smul_smul]

private lemma omega_comp_omega (N : ℕ) :
    (omega q t : SymmetricForms N →ₗ[Parameters] SymmetricForms N).comp (omega t q) =
      LinearMap.id := by
  apply Finsupp.lhom_ext
  intro a k
  have h : monomialFactor (powerFactor t q) a * monomialFactor (powerFactor q t) a = 1 := by
    simp only [monomialFactor, ← Finset.prod_mul_distrib, ← mul_pow, powerFactor_swap,
      one_pow, Finset.prod_const_one]
  simp only [LinearMap.comp_apply, LinearMap.id_apply, omega_single, mul_assoc, h, mul_one]

end OMA.S_mo_385215

open OMA.S_mo_385215 in
theorem OMA.solution : type_of% @OMA.S_mo_385215.main := by
  intro N f _
  have hintertwine := LinearMap.congr_fun (omega_comp_E N) (omega t q f)
  have hinverse := LinearMap.congr_fun (omega_comp_omega N) f
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hinverse
  simpa only [LinearMap.comp_apply, hinverse] using hintertwine
