import OMAStatements.S_mo_496887

open Matrix OMA.S_mo_496887
open scoped ComplexOrder Matrix.Norms.L2Operator

private noncomputable def weights (a : Qubits 1) : ℂ :=
  if a.1 = a.2 then ((1 / 2 : ℝ) : ℂ) else 0

-- The equal mixture of the basis states |00⟩ and |11⟩.
private noncomputable def state : Matrix (Qubits 1) (Qubits 1) ℂ := diagonal weights

private lemma state_posSemidef : state.PosSemidef := by
  apply posSemidef_diagonal_iff.mpr
  intro a
  unfold weights
  split <;> norm_num [Complex.le_def]

private lemma state_trace : state.trace = 1 := by
  rw [state, trace_diagonal, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, weights]

private lemma state_marginal :
    marginal state = diagonal (fun _ => ((1 / 2 : ℝ) : ℂ)) := by
  apply Matrix.ext
  intro a a'
  change Fin 2 at a a'
  fin_cases a <;> fin_cases a' <;>
    norm_num [marginal, state, diagonal, weights, Fin.sum_univ_two]

private lemma state_expectation (i : Fin 3) : expectation state i = 0 := by
  simp only [expectation, state, trace, diag_apply, diagonal_mul, of_apply, Fintype.sum_prod_type]
  change (∑ a : Fin 2, ∑ b : Fin 2, weights (a, b) * pauli i b b) = 0
  fin_cases i <;> norm_num [Fin.sum_univ_two, weights, pauli]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := by
  intro h
  have hm : (marginal state).PosDef := by
    rw [state_marginal, posDef_diagonal_iff]
    intro a
    norm_num [Complex.lt_def]
  have hn : marginal state ≠ 0 := by
    rw [state_marginal]
    intro he
    have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) he
    norm_num at h00
  have hnorm : Real.sqrt (∑ i : Fin 3, ‖expectation state i‖ ^ 2) < ‖marginal state‖ := by
    simpa [state_expectation] using (norm_pos_iff.mpr hn)
  have hp := h 1 state state_posSemidef state_trace hm hnorm
  have hw := posDef_diagonal_iff.mp hp ((0, 1) : Qubits 1)
  norm_num [weights] at hw
