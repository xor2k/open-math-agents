import OMAStatements.S_mo_180758

open OMA.S_mo_180758

private lemma form_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (x : Fin n → ℂ) :
    Form M (c • x) = Complex.normSq c * Form M x := by
  rw [Form, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_smul, smul_eq_mul, Complex.star_def, Complex.mul_conj]
  simp [Form, Complex.mul_re]

private lemma continuous_form {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (Form M) := by
  unfold Form Matrix.mulVec dotProduct
  simp only [Pi.star_apply]
  fun_prop

-- The curve represents every direction with both coordinates nonzero.
private lemma allPos_of_curvePos (M : Matrix (Fin 2) (Fin 2) ℂ) (h : CurvePos M) :
    AllPos M := by
  let s : Set (Fin 2 → ℂ) := Set.pi Set.univ (fun _ => ({0}ᶜ : Set ℂ))
  have hs : Dense s := dense_pi Set.univ (fun _ _ => dense_compl_singleton (0 : ℂ))
  have hc : IsClosed {x | 0 ≤ Form M x} := isClosed_le continuous_const (continuous_form M)
  have hsub : s ⊆ {x | 0 ≤ Form M x} := by
    intro x hx
    have hxne (i : Fin 2) : x i ≠ 0 := hx i (Set.mem_univ i)
    let z := x 1 / x 0
    have hz : z ≠ 0 := div_ne_zero (hxne 1) (hxne 0)
    have hcurve : (fun i : Fin 2 => z ^ ((i : ℕ) + 1)) = z • ![1, z] := by
      funext i
      fin_cases i
      · change z ^ 1 = z * 1
        simp
      · change z ^ 2 = z * z
        exact pow_two z
    have hdir : 0 ≤ Form M ![1, z] := by
      simpa only [hcurve, form_smul,
        mul_nonneg_iff_of_pos_left (Complex.normSq_pos.mpr hz)] using h z
    have hxrepr : x = x 0 • ![1, z] := by
      funext i
      fin_cases i
      · change x 0 = x 0 * 1
        simp
      · change x 1 = x 0 * (x 1 / x 0)
        field_simp [hxne 0]
    change 0 ≤ Form M x
    rw [hxrepr, form_smul]
    exact mul_nonneg (Complex.normSq_nonneg _) hdir
  intro x
  exact hc.closure_subset_iff.mpr hsub (hs x)

private def exampleMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, -1; 0, 2, 0; -1, 0, 0]

private lemma exampleMatrix_hermitian : exampleMatrix.IsHermitian := by
  change exampleMatrix.conjTranspose = exampleMatrix
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleMatrix, Matrix.conjTranspose_apply]

private lemma exampleMatrix_form (x : Fin 3 → ℂ) :
    Form exampleMatrix x =
      (star (x 0) * (-x 2) + star (x 1) * (2 * x 1) + star (x 2) * (-x 0)).re := by
  simp [Form, exampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

-- On the curve, the form is four times the product of two nonnegative factors.
private lemma exampleMatrix_curvePos : CurvePos exampleMatrix := by
  intro z
  rw [exampleMatrix_form]
  change (star (z ^ 1) * (-(z ^ 3)) + star (z ^ 2) * (2 * z ^ 2) +
    star (z ^ 3) * (-(z ^ 1))).re ≥ 0
  have h : (star (z ^ 1) * (-(z ^ 3)) + star (z ^ 2) * (2 * z ^ 2) +
      star (z ^ 3) * (-(z ^ 1))).re = 4 * z.im ^ 2 * Complex.normSq z := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring
  rw [h]
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Complex.normSq_nonneg _)

private lemma exampleMatrix_not_allPos : ¬ AllPos exampleMatrix := by
  intro h
  have htest := h ![1, 0, 1]
  rw [exampleMatrix_form] at htest
  change 0 ≤ (star (1 : ℂ) * (-1) + star (0 : ℂ) * (2 * 0) + star (1 : ℂ) * (-1)).re
    at htest
  norm_num [Complex.add_re, Complex.neg_re] at htest

theorem OMA.solution : type_of% @OMA.S_mo_180758.main := by
  constructor
  · intro M _
    exact ⟨allPos_of_curvePos M, fun h z => h _⟩
  · exact ⟨exampleMatrix, exampleMatrix_hermitian, exampleMatrix_curvePos,
      exampleMatrix_not_allPos⟩
