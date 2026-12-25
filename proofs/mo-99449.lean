import OMAStatements.S_mo_99449
import Mathlib

namespace OMA.P_mo_99449

open OMA.S_mo_99449

end OMA.P_mo_99449

open OMA.P_mo_99449 OMA.S_mo_99449 in
theorem OMA.solution : type_of% @OMA.S_mo_99449.main := by
  intro k z x y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
    · have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [this]; omega
  · have hexp : (1 + Polynomial.X : Polynomial ℤ) ^ 4 =
        1 + Polynomial.C 4 * Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 +
        Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
      simp only [map_ofNat]; ring
    refine ⟨?_, ?_, ?_, by decide, by norm_num⟩ <;>
      simp [hexp, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_one, Polynomial.coeff_X]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [tauS4]
    · intro c; funext i; fin_cases i <;> simp [tauS4, smul_eq_mul]
    · simp only [Fin.sum_univ_four, tauS4, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Complex.normSq_neg, Complex.star_def, Complex.normSq_conj]
      ring
    · intro hz lam h
      have h0 : -star (z 1) = lam * z 0 := congrFun h 0
      have h1 : star (z 0) = lam * z 1 := congrFun h 1
      have h2 : -star (z 3) = lam * z 2 := congrFun h 2
      have h3 : star (z 2) = lam * z 3 := congrFun h 3
      have h0' : -z 1 = star lam * star (z 0) := by simpa using congrArg star h0
      have h2' : -z 3 = star lam * star (z 2) := by simpa using congrArg star h2
      have hz01 : (1 + star lam * lam) * z 1 = 0 := by
        rw [h1] at h0'; linear_combination -h0'
      have hz23 : (1 + star lam * lam) * z 3 = 0 := by
        rw [h3] at h2'; linear_combination -h2'
      have hpos : (1 + star lam * lam : ℂ) ≠ 0 := by
        intro hc
        have hr : (1 + Complex.normSq lam : ℝ) = 0 := by
          have : (1 + star lam * lam : ℂ) = ((1 + Complex.normSq lam : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]; push_cast; rfl
          rw [this] at hc
          exact_mod_cast hc
        linarith [Complex.normSq_nonneg lam]
      have hz1 : z 1 = 0 := (mul_eq_zero.mp hz01).resolve_left hpos
      have hz3 : z 3 = 0 := (mul_eq_zero.mp hz23).resolve_left hpos
      have hz0 : z 0 = 0 := by rw [hz1, mul_zero] at h1; exact star_eq_zero.mp h1
      have hz2 : z 2 = 0 := by rw [hz3, mul_zero] at h3; exact star_eq_zero.mp h3
      apply hz; funext i; fin_cases i <;> assumption
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hx _ h; exact hx (congrArg Prod.snd h)
    · intro hdot
      simp only [cdot3, tauCP2, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
      have : ∑ i : Fin 3, star (y i) * star (x i) = star (∑ i : Fin 3, x i * y i) := by
        rw [star_sum]; refine Finset.sum_congr rfl fun i _ => by rw [star_mul]
      rw [this, show ∑ i : Fin 3, x i * y i = cdot3 x y from rfl, hdot, star_zero]
    · ext i <;> simp [tauCP2]
    · intro c; ext i <;> simp [tauCP2, smul_eq_mul]
    · intro hx hy hdot lam mu ⟨h1, _⟩
      have hsum : ∑ i : Fin 3, star (y i) * y i = 0 := by
        have h1' : ∑ i : Fin 3, star (y i) * y i = lam * cdot3 x y := by
          simp only [cdot3, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi : star (y i) = lam * x i := congrFun h1 i
          rw [hi]; ring
        rw [h1', hdot, mul_zero]
      have hsumR : ∑ i : Fin 3, Complex.normSq (y i) = 0 := by
        have : ∑ i : Fin 3, star (y i) * y i = ∑ i : Fin 3, ((Complex.normSq (y i) : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj]
        rw [this] at hsum
        exact_mod_cast hsum
      have hall : ∀ i : Fin 3, Complex.normSq (y i) = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hsumR i
          (Finset.mem_univ i)
      apply hy; funext i; exact Complex.normSq_eq_zero.mp (hall i)
  · refine ⟨by ring, by decide, ?_⟩
    let X0 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
    let X1 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
    let m22 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
    have hexp : (3 * X0 ^ 2 * X1 + 3 * X0 * X1 ^ 2) * (X0 + X1) =
        MvPolynomial.C 3 * (X0 ^ 3 * X1) + MvPolynomial.C 6 * (X0 ^ 2 * X1 ^ 2) +
        MvPolynomial.C 3 * (X0 * X1 ^ 3) := by
      simp only [map_ofNat]; ring
    change MvPolynomial.coeff m22 ((3 * X0 ^ 2 * X1 + 3 * X0 * X1 ^ 2) * (X0 + X1)) = 6
    rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    have h31 : X0 ^ 3 * X1 = MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 1) 1 := by
      show MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℤ) ^ 3 *
          MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℤ) = _
      rw [MvPolynomial.monomial_pow, MvPolynomial.monomial_mul, one_pow, mul_one,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    have h22 : X0 ^ 2 * X1 ^ 2 = MvPolynomial.monomial m22 1 := by
      show MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℤ) ^ 2 *
          MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℤ) ^ 2 = _
      rw [MvPolynomial.monomial_pow, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul,
        one_pow, mul_one, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h13 : X0 * X1 ^ 3 = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 3) 1 := by
      show MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℤ) *
          MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℤ) ^ 3 = _
      rw [MvPolynomial.monomial_pow, MvPolynomial.monomial_mul, one_pow, mul_one,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    have hne1 : Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 1 ≠ m22 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [m22] at this
    have hne2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 3 ≠ m22 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [m22] at this
    rw [h31, h22, h13, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    simp [hne1, hne2]
