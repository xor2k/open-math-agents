import OMAStatements.S_mo_435903

namespace OMA.P_mo_435903

open S_mo_435903 (loss)

private def coefficients : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![Matrix.diagonal ![1, 0, 1], Matrix.diagonal ![0, 1, 1]]

private def targets : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![1, 0; 0, 1], !![2, 0; 0, 2]]

private def outer (X : Matrix (Fin 2) (Fin 3) ℝ) (Y : Matrix (Fin 3) (Fin 2) ℝ)
    (p : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec (fun j => X j p) (Y p)

private lemma mul_coefficients_zero (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Y : Matrix (Fin 3) (Fin 2) ℝ) :
    X * coefficients 0 * Y = outer X Y 0 + outer X Y 2 := by
  ext j k
  rw [Matrix.mul_apply]
  simp [coefficients, outer, Matrix.vecMulVec_apply, Fin.sum_univ_three]

private lemma mul_coefficients_one (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Y : Matrix (Fin 3) (Fin 2) ℝ) :
    X * coefficients 1 * Y = outer X Y 1 + outer X Y 2 := by
  ext j k
  rw [Matrix.mul_apply]
  simp [coefficients, outer, Matrix.vecMulVec_apply, Fin.sum_univ_three]

private lemma det_sub_scalar (a : ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    (!![a, 0; 0, a] - C).det = a ^ 2 - a * (C 0 0 + C 1 1) + C.det := by
  simp [Matrix.det_fin_two, Matrix.sub_apply]
  ring

/- The determinant constraints on the first two outer products prescribe
different traces for the shared third outer product. -/
private lemma no_exact_fit (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Y : Matrix (Fin 3) (Fin 2) ℝ) (h : ∀ i, X * coefficients i * Y = targets i) :
    False := by
  have h₀ : (targets 0 - outer X Y 2).det = 0 := by
    rw [← eq_sub_of_add_eq ((mul_coefficients_zero X Y).symm.trans (h 0))]
    exact Matrix.det_vecMulVec _ _
  have h₁ : (targets 1 - outer X Y 2).det = 0 := by
    rw [← eq_sub_of_add_eq ((mul_coefficients_one X Y).symm.trans (h 1))]
    exact Matrix.det_vecMulVec _ _
  have h₂ : (outer X Y 2).det = 0 := Matrix.det_vecMulVec _ _
  change (!![(1 : ℝ), 0; 0, 1] - outer X Y 2).det = 0 at h₀
  change (!![(2 : ℝ), 0; 0, 2] - outer X Y 2).det = 0 at h₁
  rw [det_sub_scalar, h₂] at h₀ h₁
  norm_num at h₀ h₁
  linarith

private lemma exact_fit_of_loss_eq_zero (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Y : Matrix (Fin 3) (Fin 2) ℝ) (h : loss coefficients targets X Y = 0) (i : Fin 2) :
    X * coefficients i * Y = targets i := by
  ext j k
  unfold loss at h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp
      h i (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ _)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
    hj k (Finset.mem_univ _)
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hk)

private noncomputable def approxX (t : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1, 1, t⁻¹; -t, -(2 * t), 0]

private noncomputable def approxY (t : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, -t⁻¹; 2, -t⁻¹; 0, 1]

private lemma approx_loss (t : ℝ) (ht : t ≠ 0) :
    loss coefficients targets (approxX t) (approxY t) = 17 * t ^ 2 := by
  simp only [loss, Fin.sum_univ_two, mul_coefficients_zero, mul_coefficients_one,
    Matrix.sub_apply, Matrix.add_apply, outer, Matrix.vecMulVec_apply]
  simp [approxX, approxY, targets, ht, neg_mul, mul_assoc]
  ring

end OMA.P_mo_435903

open OMA.P_mo_435903 OMA.S_mo_435903 in
theorem OMA.solution : type_of% @OMA.S_mo_435903.main := by
  refine ⟨2, 3, 2, 2, coefficients, targets, ?_, ?_⟩
  · intro i j k hjk
    fin_cases i <;> simp [coefficients, Matrix.diagonal_apply_ne _ hjk]
  · rintro ⟨X, Y, hmin⟩
    have hnonneg : 0 ≤ loss coefficients targets X Y :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hzero : loss coefficients targets X Y = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne hnonneg (fun hz => hne hz.symm)
      let t := min 1 (loss coefficients targets X Y / 34)
      have ht : 0 < t := lt_min (by norm_num) (by positivity)
      have ht₁ : t ≤ 1 := min_le_left _ _
      have ht₂ : t ≤ loss coefficients targets X Y / 34 := min_le_right _ _
      have hsq : t ^ 2 ≤ t := by
        rw [pow_two]
        exact mul_le_of_le_one_right ht.le ht₁
      have hle := hmin (approxX t) (approxY t)
      rw [approx_loss t ht.ne'] at hle
      linarith
    exact no_exact_fit X Y (exact_fit_of_loss_eq_zero X Y hzero)
