import OMAStatements.S_mo_295932

/-!
In the algebra of two-by-two rational matrices, the separability element
`∑ i, E i 0 ⊗ₜ E 0 i` sends a matrix to its upper-left entry times the identity.
-/

open scoped TensorProduct
open OMA.S_mo_295932

private abbrev A := Matrix (Fin 2) (Fin 2) ℚ
private abbrev E (i j : Fin 2) : A := Matrix.single i j 1
private abbrev C := Subalgebra.center ℚ A
private noncomputable abbrev τ := t ℚ A 2 (fun i => E i 0) (fun i => E 0 i)

private theorem commute_tensor (a : A) :
    ∑ i, (a * E i 0) ⊗ₜ[ℚ] E 0 i = ∑ i, E i 0 ⊗ₜ[ℚ] (E 0 i * a) := by
  have left (i : Fin 2) : a * E i 0 = ∑ j, a j i • E j 0 := by
    ext r s
    by_cases h : s = 0
    · subst s
      simp [Matrix.sum_apply, Matrix.single_apply, Finset.sum_ite_eq']
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
      simp [Matrix.sum_apply, Ne.symm h]
  have right (i : Fin 2) : E 0 i * a = ∑ j, a i j • E 0 j := by
    ext r s
    by_cases h : r = 0
    · subst r
      simp [Matrix.sum_apply, Matrix.single_apply, Finset.sum_ite_eq']
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h]
      simp [Matrix.sum_apply, Ne.symm h]
  simp_rw [left, right, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  exact Finset.sum_comm

private theorem sum_units : ∑ i, E i 0 * E 0 i = 1 := by
  simpa only [Matrix.single_mul_single_same, mul_one] using
    (Matrix.sum_single_one : ∑ i, E i i = (1 : A))

private theorem t_eq_entry (a : A) : τ a = (Module.finrank ℚ C : ℚ) * a 0 0 := by
  have h : ∑ i, E i 0 * a * E 0 i = algebraMap ℚ A (a 0 0) := calc
    ∑ i, E i 0 * a * E 0 i = ∑ i, a 0 0 • E i i := by simp
    _ = _ := by rw [← Finset.smul_sum, Matrix.sum_single_one, Algebra.smul_def, mul_one]
  have hc : ∑ i, E i 0 * a * E 0 i ∈ C := h.symm ▸ C.algebraMap_mem _
  have hsub : (⟨_, hc⟩ : C) = algebraMap ℚ C (a 0 0) := Subtype.ext h
  rw [τ, t, dif_pos hc, hsub, Algebra.trace_algebraMap, nsmul_eq_mul]

private theorem counterexample :
    τ (E 0 1 * E 1 0) ≠ τ (E 1 0 * E 0 1) ∧
      E 1 0 ≠ 0 ∧ (∀ y : A, τ (E 1 0 * y) = 0) := by
  have hpos : 0 < Module.finrank ℚ C := Module.finrank_pos
  have hrow (y : A) : (E 1 0 * y) 0 0 = 0 :=
    Matrix.single_mul_apply_of_ne 1 (1 : Fin 2) 0 0 0 (by decide) y
  refine ⟨?_, ?_, fun y => by rw [t_eq_entry, hrow, mul_zero]⟩
  · rw [t_eq_entry, t_eq_entry, hrow, mul_zero]
    simpa using (Nat.cast_ne_zero.mpr hpos.ne' : (Module.finrank ℚ C : ℚ) ≠ 0)
  · intro hx
    have hentry := congrArg (fun a : A => a 1 0) hx
    norm_num at hentry

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295932.main) := by
  intro h
  obtain ⟨hsym, _⟩ := h ℚ A 2 (fun i => E i 0) (fun i => E 0 i) commute_tensor sum_units
  exact counterexample.1 (hsym (E 0 1) (E 1 0))
