import OMAStatements.S_mo_28124
import Mathlib

open Finset Polynomial
open OMA.S_mo_28124

/-- Subsets of size `n` contribute the coefficient of `X ^ n`. -/
private noncomputable def anglePolynomial {m : ℕ} (θ : Fin m → ℝ) : ℂ[X] :=
  ∏ i, (C ((Real.sin (θ i) : ℂ) * Complex.I) * X + C (Real.cos (θ i) : ℂ))

private lemma anglePolynomial_expansion {m : ℕ} (θ : Fin m → ℝ) :
    anglePolynomial θ =
      ∑ n ∈ range (m + 1), C (Complex.I ^ n * (e θ n : ℂ)) * X ^ n := by
  classical
  let c : ℝ →+* ℂ[X] := C.comp Complex.ofRealHom
  let q : ℂ[X] := C Complex.I * X
  have hfactor (i : Fin m) : C ((Real.sin (θ i) : ℂ) * Complex.I) * X =
      q * c (Real.sin (θ i)) := by
    change C ((Real.sin (θ i) : ℂ) * Complex.I) * X =
      (C Complex.I * X) * C (Real.sin (θ i) : ℂ)
    rw [map_mul]
    ring
  unfold anglePolynomial
  simp_rw [hfactor]
  rw [Finset.prod_add, Finset.sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [prod_mul_distrib, prod_const]
  calc
    _ = ∑ A ∈ univ.powersetCard n,
        q ^ n * c ((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ univ \ A, Real.cos (θ i)) := by
      refine sum_congr rfl fun A hA => ?_
      rw [(mem_powersetCard.mp hA).2, map_mul, map_prod, map_prod, mul_assoc]
      rfl
    _ = _ := by
      rw [← mul_sum, ← map_sum, ← e, show q ^ n = C (Complex.I ^ n) * X ^ n by
        rw [show q = C Complex.I * X from rfl, mul_pow, map_pow]]
      change C (Complex.I ^ n) * X ^ n * C (e θ n : ℂ) = _
      rw [map_mul]
      ring

private noncomputable def phase (t : ℝ) : ℂ :=
  (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I

private lemma anglePolynomial_eval {m : ℕ} (θ : Fin m → ℝ) :
    (anglePolynomial θ).eval 1 = phase (∑ i, θ i) := by
  have hphase (t : ℝ) : phase t = Complex.exp ((t : ℂ) * Complex.I) := by
    simpa [phase] using Complex.cos_add_sin_I (t : ℂ)
  simp only [anglePolynomial, eval_prod, eval_add, eval_mul, eval_C, eval_X, mul_one,
    add_comm ((Real.sin _ : ℂ) * Complex.I) _]
  change (∏ i, phase (θ i)) = phase (∑ i, θ i)
  simp_rw [hphase, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]

private lemma anglePolynomial_derivative {m : ℕ} (θ : Fin m → ℝ) :
    (derivative (anglePolynomial θ)).eval 1 =
      (anglePolynomial θ).eval 1 *
        ∑ i : Fin m, (((Real.sin (θ i) ^ 2 : ℝ) : ℂ) +
          ((Real.sin (θ i) * Real.cos (θ i) : ℝ) : ℂ) * Complex.I) := by
  classical
  -- The derivative of one factor is its value at one times its contribution to the sum.
  have hfactor (t : ℝ) :
      phase t * (((Real.sin t ^ 2 : ℝ) : ℂ) +
        (((Real.sin t * Real.cos t : ℝ) : ℂ) * Complex.I)) =
      (Real.sin t : ℂ) * Complex.I := by
    have hunit := congrArg (fun x : ℝ => (x : ℂ)) (Real.sin_sq_add_cos_sq t)
    simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at hunit
    rw [phase, Complex.ofReal_pow, Complex.ofReal_mul]
    linear_combination ((Real.sin t : ℂ) * Complex.I) * hunit +
      ((Real.sin t : ℂ) ^ 2 * (Real.cos t : ℂ)) * Complex.I_sq
  simp only [anglePolynomial, derivative_prod_finset, eval_finsetSum, derivative_add,
    derivative_C_mul_X, derivative_C, add_zero, eval_prod, eval_mul, eval_add, eval_X,
    eval_C, mul_one]
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [add_comm ((Real.sin _ : ℂ) * Complex.I) _]
  change (∏ j ∈ univ.erase i, phase (θ j)) * ((Real.sin (θ i) : ℂ) * Complex.I) =
    (∏ j, phase (θ j)) * _
  rw [← prod_erase_mul _ (fun j => phase (θ j)) hi, mul_assoc, hfactor]

private lemma coefficient_parts (n : ℕ) (r : ℝ) :
    let z := Complex.I ^ n * (r : ℂ)
    z.re = (if Even n then (-1 : ℝ) ^ (n / 2) * r else 0) ∧
    z.im = (if Odd n then (-1 : ℝ) ^ ((n - 1) / 2) * r else 0) ∧
    -(z * (n : ℂ)).re =
      (if Even n ∧ 2 ≤ n then (-1 : ℝ) ^ ((n - 2) / 2) * (n : ℝ) * r else 0) ∧
    z.im - (z * (n : ℂ)).im =
      (if Odd n ∧ 3 ≤ n then (-1 : ℝ) ^ ((n - 3) / 2) * ((n : ℝ) - 1) * r else 0) := by
  dsimp only
  have hp (k : ℕ) : Complex.I ^ (2 * k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
    rw [pow_mul, Complex.I_sq]
    push_cast
    rfl
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp he
    have ho : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr he
    rw [hp]
    simp only [he, ho, if_true, if_false, false_and, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      mul_zero, zero_mul, sub_zero, add_zero, and_true]
    have hdiv : 2 * k / 2 = k := by omega
    rw [hdiv]
    refine ⟨rfl, ?_⟩
    cases k with
    | zero => norm_num
    | succ k =>
      have hge : 2 ≤ 2 * (k + 1) := by omega
      have hdiv' : (2 * (k + 1) - 2) / 2 = k := by omega
      simp only [if_pos hge, hdiv', pow_succ, true_and]
      ring
  · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp ho
    have he : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ho
    rw [pow_succ Complex.I (2 * k), hp]
    simp only [he, ho, if_true, if_false, false_and, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
      mul_one, neg_zero, true_and]
    have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
    simp only [hdiv, true_and]
    cases k with
    | zero => norm_num
    | succ k =>
      have hge : 3 ≤ 2 * (k + 1) + 1 := by omega
      have hdiv' : (2 * (k + 1) + 1 - 3) / 2 = k := by omega
      rw [if_pos hge, hdiv', pow_succ]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_28124.main := by
  intro m θ
  let P := anglePolynomial θ
  have hvalue : P.eval 1 = ∑ n ∈ range (m + 1), Complex.I ^ n * (e θ n : ℂ) := by
    simp only [P, anglePolynomial_expansion, eval_finsetSum, eval_mul, eval_C,
      eval_X_pow, one_pow, mul_one]
  have hslope : (derivative P).eval 1 =
      ∑ n ∈ range (m + 1), (Complex.I ^ n * (e θ n : ℂ)) * (n : ℂ) := by
    simp only [P, anglePolynomial_expansion, map_sum, derivative_C_mul_X_pow,
      eval_finsetSum, eval_mul, eval_C, eval_X_pow, one_pow, mul_one]
  have h0 : (P.eval 1).re = f0 θ := by
    rw [hvalue, Complex.re_sum, f0]
    exact sum_congr rfl fun n _ => (coefficient_parts n (e θ n)).1
  have h1 : (P.eval 1).im = f1 θ := by
    rw [hvalue, Complex.im_sum, f1]
    exact sum_congr rfl fun n _ => (coefficient_parts n (e θ n)).2.1
  have h2 : -((derivative P).eval 1).re = f2 θ := by
    rw [hslope, Complex.re_sum, ← sum_neg_distrib, f2]
    exact sum_congr rfl fun n _ => (coefficient_parts n (e θ n)).2.2.1
  have h3 : (P.eval 1).im - ((derivative P).eval 1).im = f3 θ := by
    rw [hvalue, hslope, Complex.im_sum, Complex.im_sum, ← sum_sub_distrib, f3]
    exact sum_congr rfl fun n _ => (coefficient_parts n (e θ n)).2.2.2
  have hphase : P.eval 1 = phase (∑ i, θ i) := anglePolynomial_eval θ
  refine ⟨?_, ?_, fun hπ => ?_⟩
  · rw [← h0, hphase]
    simp only [phase, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
  · rw [← h1, hphase]
    simp only [phase, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]
  have hvalueπ : P.eval 1 = -1 := by
    rw [hphase, hπ]
    simp [phase]
  have hslopeπ := anglePolynomial_derivative θ
  change (derivative P).eval 1 = _ at hslopeπ
  rw [hvalueπ] at hslopeπ
  constructor
  · rw [← h2, hslopeπ]
    simp only [neg_one_mul, Complex.neg_re, neg_neg, Complex.re_sum, Complex.add_re,
      Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  · rw [← h3, hslopeπ, hvalueπ]
    simp only [neg_one_mul, Complex.neg_im, Complex.one_im, neg_zero, zero_sub, neg_neg,
      Complex.im_sum, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [Real.sin_two_mul]; ring
