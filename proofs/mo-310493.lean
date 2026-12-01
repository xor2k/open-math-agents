import OMAStatements.S_mo_310493

open scoped BigOperators Matrix
open OMA.S_mo_310493

private theorem halfWeight_sq (t : ℝ) : halfWeight t ^ 2 = eigenvalue t := by
  unfold halfWeight eigenvalue
  rw [pow_two, ← Complex.exp_add]
  congr 1
  ring

private theorem rotationPlane_det (t : ℝ) :
    ((1 - rotationPlane t).det : ℂ) =
      (1 - eigenvalue t) * (1 - (eigenvalue t)⁻¹) := by
  rw [Matrix.det_fin_two]
  simp [rotationPlane]
  have hinv : (eigenvalue t)⁻¹ = Complex.exp (-(t : ℂ) * Complex.I) := by
    rw [eigenvalue, neg_mul, Complex.exp_neg]
  rw [hinv, eigenvalue]
  simp only [Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  calc
    _ = (1 - (Real.cos t : ℂ)) ^ 2 - ((Real.sin t : ℂ) * Complex.I) ^ 2 := by
      rw [mul_pow, Complex.I_sq]
      ring
    _ = _ := by ring

private theorem plane_quotient (t : ℝ) (ht : eigenvalue t ≠ 1) :
    ((halfWeight t)⁻¹ - halfWeight t) / ((1 - rotationPlane t).det : ℂ) =
      halfWeight t / (eigenvalue t - 1) := by
  rw [rotationPlane_det]
  have h₁ : 1 - eigenvalue t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have h₂ : 1 - (eigenvalue t)⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (inv_eq_one.not.mpr ht))
  apply (div_eq_div_iff (mul_ne_zero h₁ h₂) (sub_ne_zero.mpr ht)).mpr
  have hμ : halfWeight t ≠ 0 := Complex.exp_ne_zero _
  rw [← halfWeight_sq]
  field_simp [hμ]

private theorem spinSupertrace_factor {n : ℕ} (t : Fin n → ℝ) (s : Bool) :
    spinSupertrace t s =
      (if s then -1 else 1) * ∏ j, ((halfWeight (t j))⁻¹ - halfWeight (t j)) := by
  unfold spinSupertrace
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
    if b then -halfWeight (t j) else (halfWeight (t j))⁻¹)]
  simp [sub_eq_add_neg, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_310493.main := by
  intro k t s ht
  let μ : Fin (k + 1) → ℂ :=
    fun j => if s && (j == 0) then -halfWeight (t j) else halfWeight (t j)
  refine ⟨μ, fun _ => rfl, ?_, ?_⟩
  · intro j
    dsimp [μ]
    split <;> simp [halfWeight_sq]
  · have hblock :
        Matrix.blockDiagonal (fun j => 1 - rotationPlane (t j)) =
          1 - Matrix.blockDiagonal (fun j => rotationPlane (t j)) := by
      change Matrix.blockDiagonal
        ((1 : Fin (k + 1) → Matrix (Fin 2) (Fin 2) ℝ) - fun j => rotationPlane (t j)) = _
      rw [Matrix.blockDiagonal_sub, Matrix.blockDiagonal_one]
    have hdet :
        ((1 - Matrix.blockDiagonal (fun j => rotationPlane (t j))).det : ℂ) =
          ∏ j, ((1 - rotationPlane (t j)).det : ℂ) := by
      rw [← hblock, Matrix.det_blockDiagonal, Complex.ofReal_prod]
    rw [spinSupertrace_factor, hdet, mul_div_assoc, ← Finset.prod_div_distrib]
    calc
      _ = (if s then -1 else 1) * ∏ j, halfWeight (t j) / (eigenvalue (t j) - 1) := by
        congr 1
        exact Finset.prod_congr rfl fun j _ => plane_quotient (t j) (ht j)
      _ = _ := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        cases s <;> simp [μ, Fin.succ_ne_zero, neg_div]
