import OMAStatements.S_mo_422857

namespace OMA.S_mo_422857

open Polynomial

private theorem smooth_deriv {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv a) :=
  (contDiff_infty_iff_deriv.mp ha).2

private def spectralSum (n : ℕ) (a : ℕ → ℝ → ℝ) (z x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), a (n - j) x * z ^ j

private theorem smooth_spectralSum {n : ℕ} {a : ℕ → ℝ → ℝ} {z : ℝ}
    (ha : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (a j)) :
    ContDiff ℝ (⊤ : ℕ∞) (spectralSum n a z) :=
  ContDiff.sum fun j _ => (ha (n - j)).mul contDiff_const

private theorem deriv_spectralSum {n : ℕ} {a : ℕ → ℝ → ℝ} {z : ℝ}
    (ha : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (a j)) :
    deriv (spectralSum n a z) = spectralSum n (fun j => deriv (a j)) z := by
  funext x
  unfold spectralSum
  rw [deriv_fun_sum]
  · simp only [deriv_mul_const_field]
  · intro j _
    exact (((contDiff_infty_iff_deriv.mp (ha (n - j))).1 x).mul_const (z ^ j))

private noncomputable def spectralPolynomial (n : ℕ) (a : ℕ → ℝ → ℝ) (x : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), monomial j (a (n - j) x)

private theorem eval_spectralPolynomial (n : ℕ) (a : ℕ → ℝ → ℝ) (x z : ℝ) :
    (spectralPolynomial n a x).eval z = spectralSum n a z x := by
  simp only [spectralPolynomial, spectralSum, eval_finsetSum, eval_monomial]

-- adapted from `coeff_α` in proofs/oeis-a026589.lean
private theorem coeff_spectralPolynomial {n k : ℕ} (hk : k ≤ n) (a : ℕ → ℝ → ℝ) (x : ℝ) :
    (spectralPolynomial n a x).coeff k = a (n - k) x := by
  unfold spectralPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff, if_pos hk]

/-- Eliminating the two auxiliary functions gives a third-order equation for the first. -/
private theorem eliminate {q F G H : ℝ → ℝ} {z : ℝ}
    (hq : Differentiable ℝ q) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (eqF : ∀ y, deriv F y = 2 * (G y - F y))
    (eqG : ∀ y, z * deriv G y = q y * F y - H y)
    (eqH : ∀ y, deriv H y = 2 * H y - 2 * q y * G y) (x : ℝ) :
    z * (4 * deriv F x - deriv (deriv (deriv F)) x) =
      -2 * (2 * q x * deriv F x + deriv q x * F x) := by
  have dF := (contDiff_infty_iff_deriv.mp hF).1
  have dF' := (contDiff_infty_iff_deriv.mp (smooth_deriv hF)).1
  have dF'' := (contDiff_infty_iff_deriv.mp (smooth_deriv (smooth_deriv hF))).1
  have dG' := (contDiff_infty_iff_deriv.mp (smooth_deriv hG)).1
  have G_eq : G = fun y => F y + (1 / 2) * deriv F y := by
    funext y
    linarith [eqF y]
  have G'_eq : deriv G = fun y => deriv F y + (1 / 2) * deriv (deriv F) y := by
    funext y
    rw [G_eq]
    exact ((dF y).hasDerivAt.add ((dF' y).hasDerivAt.const_mul (1 / 2))).deriv
  have G''_eq : deriv (deriv G) x = deriv (deriv F) x + (1 / 2) * deriv (deriv (deriv F)) x := by
    rw [G'_eq]
    exact ((dF' x).hasDerivAt.add ((dF'' x).hasDerivAt.const_mul (1 / 2))).deriv
  have H_eq : H = fun y => q y * F y - z * deriv G y := by
    funext y
    linarith [eqG y]
  have H'_eq : deriv H x = deriv q x * F x + q x * deriv F x - z * deriv (deriv G) x := by
    rw [H_eq]
    exact (((hq x).hasDerivAt.mul (dF x).hasDerivAt).sub
      ((dG' x).hasDerivAt.const_mul z)).deriv
  have hx := eqH x
  rw [H'_eq, G''_eq, H_eq, G'_eq, G_eq] at hx
  linear_combination 2 * hx

end OMA.S_mo_422857

open Polynomial OMA.S_mo_422857

theorem OMA.solution : type_of% @OMA.S_mo_422857.main := by
  intro n u f g h hu hf hg _hh _hf0 hF hG hH l hl hln x
  let q : ℝ → ℝ := fun y => 4 * u y - deriv (deriv u) y
  have du := (contDiff_infty_iff_deriv.mp hu).1
  have du'' := (contDiff_infty_iff_deriv.mp (smooth_deriv (smooth_deriv hu))).1
  have hq : Differentiable ℝ q := (du.const_mul 4).sub du''
  have hq' : deriv q x = 4 * deriv u x - deriv (deriv (deriv u)) x :=
    (((du x).hasDerivAt.const_mul 4).sub (du'' x).hasDerivAt).deriv
  have hf' (j : ℕ) := smooth_deriv (hf j)
  have hf'' (j : ℕ) := smooth_deriv (hf' j)
  have equation :
      X * (C 4 * spectralPolynomial n (fun j => deriv (f j)) x -
        spectralPolynomial n (fun j => deriv (deriv (deriv (f j)))) x) =
      C (-2) * (C (2 * q x) * spectralPolynomial n (fun j => deriv (f j)) x +
        C (deriv q x) * spectralPolynomial n f x) := by
    apply Polynomial.funext
    intro z
    simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C, eval_spectralPolynomial]
    have hz := eliminate (q := q) (F := spectralSum n f z) (G := spectralSum n g z)
      (H := spectralSum n h z) hq (smooth_spectralSum hf) (smooth_spectralSum hg)
      (hF z) (hG z) (hH z) x
    simpa only [deriv_spectralSum hf, deriv_spectralSum hf', deriv_spectralSum hf''] using hz
  -- The factor of the spectral parameter shifts the coefficient by one.
  let k := n - l
  have hk : k ≤ n := by dsimp [k]; omega
  have hks : k + 1 ≤ n := by dsimp [k]; omega
  have hleft : n - k = l := by dsimp [k]; omega
  have hright : n - (k + 1) = l - 1 := by dsimp [k]; omega
  have hc := congrArg (fun p : ℝ[X] => p.coeff (k + 1)) equation
  simp only [coeff_X_mul, coeff_sub, coeff_C_mul, coeff_add,
    coeff_spectralPolynomial hk, coeff_spectralPolynomial hks, hleft, hright, hq'] at hc
  exact hc
