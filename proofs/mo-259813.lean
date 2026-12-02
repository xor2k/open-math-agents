import OMAStatements.S_mo_259813

open Matrix Unitary

private lemma trace_in_basis {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℝ)) (M : Matrix n n ℝ) :
    (conjStarAlgAut ℝ _ (star U) M).trace = M.trace := by
  -- adapted from `hermFn_trace` in proofs/Green100.green_100.parts.ii.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.lean
  rw [conjStarAlgAut_star_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.mul_star_self_of_mem U.property, Matrix.one_mul]

private lemma posDef_in_basis {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℝ)) {M : Matrix n n ℝ} (hM : M.PosDef) :
    (conjStarAlgAut ℝ _ (star U) M).PosDef := by
  rw [conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose]
  exact hM.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr Unitary.isUnit_coe)

private lemma trace_diagonal_left {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (M : Matrix n n ℝ) :
    (diagonal d * M).trace = ∑ i, d i * M i i := by
  -- adapted from `trace_diagonal_product` in proofs/mo-310296.lean
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]

theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB
  let U := hB.isHermitian.eigenvectorUnitary
  let e := conjStarAlgAut ℝ _ (star U)
  change (∀ i, 0 < e A i i / A.trace) ∧
    (∑ i, e A i i / A.trace) = 1 ∧
    (A * B).trace / A.trace =
      ∑ i, (e A i i / A.trace) * hB.isHermitian.eigenvalues i ∧
    ∃ B' : Matrix n n ℝ, B'.PosDef ∧ A * B' = B' * A ∧
      (A * B').trace = (A * B).trace
  have heA : (e A).PosDef := posDef_in_basis U hA
  have ht : 0 < A.trace := hA.trace_pos
  have heB : e B = diagonal hB.isHermitian.eigenvalues := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
      hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨fun i => div_pos heA.diag_pos ht, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    change (e A).trace / A.trace = 1
    rw [trace_in_basis U A, div_self ht.ne']
  · calc
      (A * B).trace / A.trace = (e A * e B).trace / A.trace := by
        rw [← map_mul e, trace_in_basis U (A * B)]
      _ = ∑ i, (e A i i / A.trace) * hB.isHermitian.eigenvalues i := by
        rw [Matrix.trace_mul_comm, heB, trace_diagonal_left, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, div_mul_eq_mul_div]
  · let V := hA.isHermitian.eigenvectorUnitary
    let f := conjStarAlgAut ℝ _ (star V)
    let D := diagonal (fun i => f B i i)
    let B' := f.symm D
    have hfA : f A = diagonal hA.isHermitian.eigenvalues := by
      simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
        hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have hfB : (f B).PosDef := posDef_in_basis V hB
    have hD : D.PosDef := Matrix.posDef_diagonal_iff.mpr fun i => hfB.diag_pos
    have hB' : f B' = D := f.apply_symm_apply D
    refine ⟨B', ?_, ?_, ?_⟩
    · simpa only [B', f, conjStarAlgAut_symm] using posDef_in_basis (star V) hD
    · apply f.injective
      change f (A * B') = f (B' * A)
      rw [map_mul f, map_mul f, hfA, hB']
      exact (Matrix.commute_diagonal _ _).eq
    · calc
        (A * B').trace = (f A * D).trace := by
          rw [← hB', ← map_mul f, trace_in_basis V (A * B')]
        _ = (f A * f B).trace := by
          rw [hfA, trace_diagonal_left, trace_diagonal_left]
          simp only [D, Matrix.diagonal_apply_eq]
        _ = (A * B).trace := by
          rw [← map_mul f, trace_in_basis V (A * B)]
