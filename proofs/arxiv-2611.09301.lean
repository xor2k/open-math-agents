import OMAStatements.S_arxiv_2611_09301

open OMA.S_arxiv_2611_09301 (energyBlock)

private theorem energyBlock_tail (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (n : ℕ) :
    (energyBlock V N α E (n + 1)).submatrix Fin.succ Fin.succ = energyBlock V N α E n := by
  ext i j
  have h : n + 1 - 1 - (i.val + 1) = n - 1 - i.val := by omega
  simp only [Matrix.submatrix_apply, energyBlock, Fin.val_succ, Nat.add_right_cancel_iff, h]

private theorem energyBlock_eq_zero (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) {n : ℕ}
    {i j : Fin n} (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    energyBlock V N α E n i j = 0 := by
  have hne : i.val ≠ j.val := by omega
  have hnadj : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
  simp only [energyBlock, if_neg hne, if_neg hnadj]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E _ _ _
  refine ⟨Matrix.det_fin_zero, ?_, ?_⟩
  · intro _
    rw [Matrix.det_fin_one]
    simp [energyBlock]
  intro k _
  let A := energyBlock V N α E (k + 2)
  let B := A.submatrix Fin.succ (1 : Fin (k + 2)).succAbove
  have hdiag : A 0 0 = E - V ((k + 1 : ℕ) / (N : ℝ)) := by
    simp [A, energyBlock]
  have hoff : A 0 1 = -(α : ℂ) := by
    simp [A, energyBlock]
  have hrow (j : Fin k) : A 0 j.succ.succ = 0 := by
    apply energyBlock_eq_zero
    simp only [Fin.val_zero, Fin.val_succ]
    omega
  have htail : A.submatrix Fin.succ Fin.succ = energyBlock V N α E (k + 1) :=
    energyBlock_tail V N α E (k + 1)
  have hBtail : B.submatrix Fin.succ Fin.succ = energyBlock V N α E k := by
    calc
      _ = (A.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := by
        ext i j
        simp only [B, Matrix.submatrix_apply, Fin.one_succAbove_succ]
      _ = _ := by rw [htail, energyBlock_tail]
  have hBzero : B 0 0 = -(α : ℂ) := by
    simp [B, A, energyBlock]
  have hcolumn (i : Fin k) : B i.succ 0 = 0 := by
    change A i.succ.succ 0 = 0
    apply energyBlock_eq_zero
    simp only [Fin.val_zero, Fin.val_succ]
    omega
  have hBdet : (A.submatrix Fin.succ (1 : Fin (k + 2)).succAbove).det =
      -(α : ℂ) * (energyBlock V N α E k).det := by
    change B.det = _
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hBtail]
    simp [hBzero, hcolumn]
  change A.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.succAbove_zero, hdiag, htail, Fin.succ_zero_eq_one,
    Fin.val_one, hoff, hBdet, hrow, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    pow_zero, pow_one, one_mul]
  ring
