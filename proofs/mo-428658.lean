import OMAStatements.S_mo_428658

open MeasureTheory OMA.S_mo_428658

-- adapted from `compactSpace_orthogonalGroup4` in proofs/oeis-a246860.lean
private theorem abs_entry_le_one {n : ℕ} (R : Matrix.orthogonalGroup (Fin n) ℝ)
    (i j : Fin n) : |R.val i j| ≤ 1 := by
  have hdiag : (R.val * R.val.transpose) i i = 1 := by
    rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp R.property]
    simp
  have hrow : ∑ k, (R.val i k) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using hdiag
  have hsq : (R.val i j) ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (R.val i k)) (Finset.mem_univ j)
  exact abs_le_of_sq_le_sq (by simpa using hsq) zero_le_one

private theorem abs_trace_le_entrySum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix.orthogonalGroup (Fin n) ℝ) : |Matrix.trace (R.val * M)| ≤ entrySum M := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, entrySum]
  calc
    |∑ i, ∑ j, R.val i j * M j i| ≤ ∑ i, |∑ j, R.val i j * M j i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |R.val i j * M j i| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |M j i| := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_entry_le_one R i j)
    _ = ∑ i, ∑ j, |M i j| := Finset.sum_comm

theorem OMA.solution : type_of% @OMA.S_mo_428658.main := by
  intro n M μ _ _
  let f : Matrix.orthogonalGroup (Fin n) ℝ → ℝ :=
    fun R => Real.exp (Matrix.trace (R.val * M))
  have hcont : Continuous f :=
    Real.continuous_exp.comp ((continuous_subtype_val.matrix_mul continuous_const).matrix_trace)
  have hlower (R : Matrix.orthogonalGroup (Fin n) ℝ) : Real.exp (-entrySum M) ≤ f R :=
    Real.exp_le_exp.mpr (abs_le.mp (abs_trace_le_entrySum M R)).1
  have hupper (R : Matrix.orthogonalGroup (Fin n) ℝ) : f R ≤ Real.exp (entrySum M) :=
    Real.exp_le_exp.mpr (abs_le.mp (abs_trace_le_entrySum M R)).2
  have hf : Integrable f μ := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (Real.exp (entrySum M)) ?_
    exact ae_of_all μ fun R => by
      simpa only [f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hupper R
  constructor
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const (Real.exp (-entrySum M))) hf hlower
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hf (integrable_const (Real.exp (entrySum M))) hupper
