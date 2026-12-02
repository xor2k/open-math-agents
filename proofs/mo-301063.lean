import OMAStatements.S_mo_301063

-- adapted from `trace_conjTranspose_re` in proofs/mo-314826.lean
private lemma trace_conjTranspose_re {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    (Matrix.conjTranspose A).trace.re = A.trace.re := by
  rw [Matrix.trace_conjTranspose]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_301063.main := by
  intro n A
  rw [Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.add_re, trace_conjTranspose_re]
  ring
