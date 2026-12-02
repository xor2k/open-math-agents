import OMAStatements.S_mo_344894

open OMA.S_mo_344894

theorem OMA.solution : type_of% @OMA.S_mo_344894.main := by
  intro R M _ _ _ n P hdet hdiv T
  choose S' hS' using fun i => hdiv (Matrix.det P) hdet (T i)
  refine ⟨matVecMul P.adjugate S', ?_⟩
  ext i
  simp only [matVecMul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hmul : ∀ k : Fin n, (∑ j : Fin n, P i j * P.adjugate j k) • S' k =
      (if i = k then Matrix.det P else 0) • S' k := by
    intro k
    have h := congr_fun (congr_fun (Matrix.mul_adjugate P) i) k
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    rw [h]
    split_ifs <;> simp
  simp_rw [← Finset.sum_smul, hmul]
  simp [hS']
