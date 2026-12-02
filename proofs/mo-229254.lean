import OMAStatements.S_mo_229254

open Polynomial
open OMA.S_mo_229254 (P5 P6)

-- adapted from `coeff_eq_zero_of_eval_grid_zero` in proofs/mo-431129.lean
private lemma coeffs_eq_of_eval_eq {n : ℕ} (a b : Fin n → ℂ)
    (h : ∀ x : ℂ, ∑ i : Fin n, a i * x ^ (i : ℕ) = ∑ i : Fin n, b i * x ^ (i : ℕ))
    (i : Fin n) : a i = b i := by
  have hp : (∑ j : Fin n, C (a j) * X ^ (j : ℕ)) =
      ∑ j : Fin n, C (b j) * X ^ (j : ℕ) := by
    apply Polynomial.funext
    intro x
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using h x
  simpa only [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] using congrArg (fun f : ℂ[X] => f.coeff i) hp

private lemma quadratic_linear_resultant {b c d e t : ℂ}
    (hquad : t ^ 2 + b * t + c = 0) (hlin : d * t + e = 0) :
    e ^ 2 - b * d * e + c * d ^ 2 = 0 := by
  linear_combination d ^ 2 * hquad + (e - d * t - b * d) * hlin

private lemma quintic_vanishes (a1 a2 a3 a4 p q r : ℂ)
    (h : ∀ x : ℂ, x ^ 5 - (a1 + 5) * x ^ 4 + (a2 + 10) * x ^ 3 -
        (a3 + 10) * x ^ 2 + (a4 + 5) * x - 1 =
      (x ^ 3 + p * x ^ 2 + q * x - 1) * (x ^ 2 + r * x + 1)) :
    P5 a1 a2 a3 a4 = 0 := by
  have hcoeffs := coeffs_eq_of_eval_eq
    ![0, a4 + 5, -(a3 + 10), a2 + 10, -(a1 + 5)]
    ![0, q - r, p + q * r - 1, 1 + p * r + q, p + r] (by
      intro x
      simp [Fin.sum_univ_succ]
      linear_combination h x)
  have h1 : -(a1 + 5) = p + r := hcoeffs 4
  have h2 : a2 + 10 = 1 + p * r + q := hcoeffs 3
  have h3 : -(a3 + 10) = p + q * r - 1 := hcoeffs 2
  have h4 : a4 + 5 = q - r := hcoeffs 1
  -- Comparing coefficients at complementary degrees gives two quadratic equations in r.
  have hquad : r ^ 2 + (a1 + 4) * r + (a2 - a4 + 4) = 0 := by
    linear_combination h2 - r * h1 - h4
  have hquad' : r ^ 2 + (a4 + 4) * r + (a3 - a1 + 4) = 0 := by
    linear_combination -h3 + h1 + r * h4
  have hlin : (a1 - a4) * r + (a2 - a3 + a1 - a4) = 0 := by
    linear_combination hquad - hquad'
  calc
    P5 a1 a2 a3 a4 =
        (a2 - a3 + a1 - a4) ^ 2 -
          (a1 + 4) * (a1 - a4) * (a2 - a3 + a1 - a4) +
          (a2 - a4 + 4) * (a1 - a4) ^ 2 := by
      unfold P5
      ring
    _ = 0 := quadratic_linear_resultant hquad hlin

private lemma sextic_vanishes (a1 a2 a3 a4 a5 p q r s : ℂ)
    (h : ∀ x : ℂ, x ^ 6 - (a1 + 6) * x ^ 5 + (a2 + 15) * x ^ 4 -
        (a3 + 20) * x ^ 3 + (a4 + 15) * x ^ 2 - (a5 + 6) * x + 1 =
      (x ^ 3 + p * x ^ 2 + q * x - 1) * (x ^ 3 + r * x ^ 2 + s * x - 1)) :
    P6 a1 a2 a3 a4 a5 = 0 := by
  have hcoeffs := coeffs_eq_of_eval_eq
    ![0, -(a5 + 6), a4 + 15, -(a3 + 20), a2 + 15, -(a1 + 6)]
    ![0, -(q + s), q * s - (p + r), p * s + q * r - 2, p * r + (q + s), p + r] (by
      intro x
      simp [Fin.sum_univ_succ]
      linear_combination h x)
  have h1 : -(a1 + 6) = p + r := hcoeffs 5
  have h2 : a2 + 15 = p * r + (q + s) := hcoeffs 4
  have h3 : -(a3 + 20) = p * s + q * r - 2 := hcoeffs 3
  have h4 : a4 + 15 = q * s - (p + r) := hcoeffs 2
  have h5 : -(a5 + 6) = -(q + s) := hcoeffs 1
  let pSum := -(a1 + 6)
  let qSum := a5 + 6
  let pProd := a2 - a5 + 9
  let qProd := a4 - a1 + 9
  let cross := -a3 - 18
  have hpSum : pSum = p + r := h1
  have hqSum : qSum = q + s := by
    dsimp [qSum]
    linear_combination -h5
  have hpProd : pProd = p * r := by
    dsimp [pProd]
    linear_combination h2 - hqSum
  have hqProd : qProd = q * s := by
    dsimp [qProd]
    linear_combination h4 + h1
  have hcross : cross = p * s + q * r := by
    dsimp [cross]
    linear_combination h3
  -- The mixed coefficient satisfies a quadratic determined by the two sums and products.
  calc
    P6 a1 a2 a3 a4 a5 =
        -(cross ^ 2 - pSum * qSum * cross + pSum ^ 2 * qProd +
          qSum ^ 2 * pProd - 4 * pProd * qProd) := by
      unfold P6 pSum qSum pProd qProd cross
      ring
    _ = 0 := by
      rw [hpSum, hqSum, hpProd, hqProd, hcross]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_229254.main :=
  ⟨quintic_vanishes, sextic_vanishes⟩
