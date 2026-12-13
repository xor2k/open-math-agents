import OMAStatements.S_mo_191895

open OMA.S_mo_191895

theorem OMA.solution : type_of% @OMA.S_mo_191895.main := by
  intro E _ _ T n hT hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hp (j : ℕ) : ‖T ^ j‖ ≤ 1 := by
    induction j with
    | zero => simpa only [pow_zero] using h1
    | succ j ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg _) hT)
  have ht : (T - 1) * cesaroAvg E T n = (n : ℝ)⁻¹ • (T ^ n - 1) := by
    rw [cesaroAvg, mul_smul_comm, Finset.mul_sum]
    simp only [sub_mul, one_mul, ← pow_succ', Finset.sum_range_sub, pow_zero]
  refine ⟨?_, ?_, ht, ?_⟩
  · have hs : ‖∑ j ∈ Finset.range n, T ^ j‖ ≤ (n : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simpa using Finset.sum_le_sum (s := Finset.range n) (fun j _ => hp j)
    rw [cesaroAvg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn')]
    exact (mul_le_mul_of_nonneg_left hs (inv_pos.mpr hn').le).trans (inv_mul_cancel₀ hn'.ne').le
  · rw [cesaroAvg, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    simp only [← pow_succ, ← pow_succ']
  · rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn'), div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hn').le
    exact (norm_sub_le _ _).trans ((add_le_add (hp n) h1).trans (by norm_num))
