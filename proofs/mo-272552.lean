import OMAStatements.S_mo_272552

/-!
Mark L. Stone's comment on MathOverflow 272552 rewrites the inverse constraint as
`Ly = MLx` with `y ≥ 0` and `L` invertible. Here two positive definite
stochastic matrices fix the uniform vector and admit nonnegative solutions
of this equation. At their midpoint, a linear combination of the three
coordinate equations forces the first coordinate of every solution to be negative.
-/

open OMA.S_mo_272552
open Matrix

private noncomputable def leftMatrix : Mat 3 :=
  !![7 / 9, 1 / 9, 1 / 9; 1 / 9, 7 / 9, 1 / 9; 1 / 9, 1 / 9, 7 / 9]

private noncomputable def rightMatrix : Mat 3 :=
  !![6 / 9, 2 / 9, 1 / 9; 2 / 9, 5 / 9, 2 / 9; 1 / 9, 2 / 9, 6 / 9]

private noncomputable def dataMatrix : Mat 3 :=
  !![2, 1 / 2, 1 / 2; 1 / 2, 5, 1 / 2; 1 / 2, 1 / 2, 17]

private noncomputable def input : Fin 3 → ℝ := fun _ => 1 / 3

/-- The quadratic form of a symmetric matrix with nonnegative off-diagonal entries
splits into squares with the diagonal dominance margins as coefficients. -/
private theorem posDef_of_strict_dominance (a b c d e f : ℝ)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha : 0 < a - d - e) (hb : 0 < b - d - f) (hc : 0 < c - e - f) :
    (!![a, d, e; d, b, f; e, f, c] : Mat 3).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · intro v hv
    have hform :
        star v ⬝ᵥ (!![a, d, e; d, b, f; e, f, c] *ᵥ v) =
          (a - d - e) * v 0 ^ 2 + (b - d - f) * v 1 ^ 2 + (c - e - f) * v 2 ^ 2 +
          d * (v 0 + v 1) ^ 2 + e * (v 0 + v 2) ^ 2 + f * (v 1 + v 2) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
      ring
    rw [hform]
    have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    fin_cases i <;> have hs := sq_pos_of_ne_zero hi <;> positivity

private theorem left_posDef : leftMatrix.PosDef := by
  apply posDef_of_strict_dominance <;> norm_num

private theorem right_posDef : rightMatrix.PosDef := by
  apply posDef_of_strict_dominance <;> norm_num

private theorem data_posDef : dataMatrix.PosDef := by
  apply posDef_of_strict_dominance <;> norm_num

private theorem left_input : leftMatrix.mulVec input = input := by
  ext i
  fin_cases i <;> norm_num [leftMatrix, input, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem right_input : rightMatrix.mulVec input = input := by
  ext i
  fin_cases i <;> norm_num [rightMatrix, input, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem left_feasible (spd : Bool) : leftMatrix ∈ feasible dataMatrix input spd := by
  refine ⟨?_, ?_, (Matrix.isUnit_iff_isUnit_det _).mp left_posDef.isUnit,
    fun _ => left_posDef, ![0, 3 / 2, 15 / 2], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [leftMatrix]
  · intro j
    fin_cases j <;> norm_num [leftMatrix, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num
  · rw [left_input]
    ext i
    fin_cases i <;> norm_num [leftMatrix, dataMatrix, input, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]

private theorem right_feasible (spd : Bool) : rightMatrix ∈ feasible dataMatrix input spd := by
  refine ⟨?_, ?_, (Matrix.isUnit_iff_isUnit_det _).mp right_posDef.isUnit,
    fun _ => right_posDef, ![0, 0, 9], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [rightMatrix]
  · intro j
    fin_cases j <;> norm_num [rightMatrix, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num
  · rw [right_input]
    ext i
    fin_cases i <;> norm_num [rightMatrix, dataMatrix, input, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]

private theorem midpoint_not_feasible (spd : Bool) :
    midpoint ℝ leftMatrix rightMatrix ∉ feasible dataMatrix input spd := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  rintro ⟨_, _, _, _, y, hy, hvec⟩
  have hmid : (((2 : ℝ)⁻¹) • (leftMatrix + rightMatrix)).mulVec input = input := by
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, left_input, right_input]
    ext i
    norm_num [input, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hmid] at hvec
  have h0 := congrFun hvec (0 : Fin 3)
  have h1 := congrFun hvec (1 : Fin 3)
  have h2 := congrFun hvec (⟨2, by decide⟩ : Fin 3)
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, leftMatrix, rightMatrix, dataMatrix, input] at h0 h1 h2
  -- The row combination with coefficients (49, -11, -5) isolates the first coordinate.
  have hy0 : 33 * y 0 = -3 := by
    linear_combination 49 * h0 - 11 * h1 - 5 * h2
  linarith only [hy0, hy 0]

theorem OMA.solution : type_of% @OMA.S_mo_272552.main := by
  refine ⟨3, dataMatrix, input, ?_, data_posDef, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [dataMatrix]
  · intro i
    norm_num [input]
  · norm_num [input, Fin.sum_univ_succ]
  · intro spd E _ _ C f hC himage
    have hconv := hC.affine_image f
    rw [himage] at hconv
    exact midpoint_not_feasible spd (hconv.midpoint_mem (left_feasible spd) (right_feasible spd))
