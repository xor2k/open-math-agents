import OMAStatements.S_mo_26365

open Filter Topology
open OMA.S_mo_26365

private def counterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, -1; -1, 1, 0; 1, 0, 1]

private theorem jacobi_apply (x : Fin 3 → ℝ) :
    jacobi counterexampleMatrix 0 x = ![x 1 + x 2, x 0, -x 0] := by
  funext i
  unfold jacobi
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  fin_cases i <;> simp [counterexampleMatrix, Fin.sum_univ_three]
  ring

/-- The ordinary Jacobi map is nilpotent of index three. -/
private theorem jacobi_cube (x : Fin 3 → ℝ) :
    (jacobi counterexampleMatrix 0)^[3] x = 0 := by
  change jacobi counterexampleMatrix 0
    (jacobi counterexampleMatrix 0 (jacobi counterexampleMatrix 0 x)) = 0
  simp only [jacobi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ext i
  fin_cases i <;> simp

private theorem jacobi_converges (x : Fin 3 → ℝ) :
    convergesFrom (jacobi counterexampleMatrix 0) x := by
  refine ⟨0, (tendsto_add_atTop_iff_nat 3).mp ?_⟩
  have hzero (k : ℕ) : (jacobi counterexampleMatrix 0)^[k + 3] x = 0 := by
    rw [Nat.add_comm k 3, Function.iterate_add_apply, jacobi_cube]
  exact tendsto_const_nhds.congr (fun k => (hzero k).symm)

/-- A two-cycle on the boundary of the nonnegative orthant prevents convergence. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro h
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  let e₁ : Fin 3 → ℝ := ![0, 1, 0]
  let step := projection ∘ jacobi counterexampleMatrix 0
  have hdiag (i : Fin 3) : counterexampleMatrix i i ≠ 0 := by
    fin_cases i <;> norm_num [counterexampleMatrix]
  have hnonneg (i : Fin 3) : 0 ≤ e₀ i := by
    fin_cases i <;> norm_num [e₀]
  have h01 : step e₀ = e₁ := by
    simp only [step, Function.comp_apply, jacobi_apply]
    funext i
    fin_cases i <;> norm_num [e₀, e₁, projection, max_def, Matrix.cons_val_two]
  have h10 : step e₁ = e₀ := by
    simp only [step, Function.comp_apply, jacobi_apply]
    funext i
    fin_cases i <;> norm_num [e₀, e₁, projection, max_def, Matrix.cons_val_two]
  obtain ⟨y, hy⟩ := h 3 counterexampleMatrix 0 hdiag jacobi_converges e₀ hnonneg
  have heven (k : ℕ) : step^[2 * k] e₀ = e₀ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h01, h10]
  have hodd (k : ℕ) : step^[2 * k + 1] e₀ = e₁ := by
    rw [Function.iterate_succ_apply', heven, h01]
  have ht : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2 * k; omega) tendsto_id
  have ht' : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2 * k + 1; omega) tendsto_id
  have hy₀ : y = e₀ := tendsto_nhds_unique (hy.comp ht)
    (tendsto_const_nhds.congr fun k => (heven k).symm)
  have hy₁ : y = e₁ := tendsto_nhds_unique (hy.comp ht')
    (tendsto_const_nhds.congr fun k => (hodd k).symm)
  have heq := congrFun (hy₀.symm.trans hy₁) (0 : Fin 3)
  norm_num [e₀, e₁] at heq
