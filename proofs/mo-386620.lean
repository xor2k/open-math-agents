import OMAStatements.S_mo_386620

open OMA.S_mo_386620

lemma oma386620_trace_cycle (A B C : Mat) :
    ((A * B) * C).trace = ((B * C) * A).trace := by
  rw [mul_assoc, Matrix.trace_mul_comm A (B * C)]

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  constructor
  · intro A B C
    refine ⟨?_, ?_, ?_⟩
    · simp only [omega, sub_mul, Matrix.trace_sub]
      rw [oma386620_trace_cycle A B C, oma386620_trace_cycle B A C,
        oma386620_trace_cycle A C B]
    · simp [omega]
    · simp only [omega, sub_mul, Matrix.trace_sub]
      rw [oma386620_trace_cycle A B A, sub_self]
  · let A : Mat := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    let B : Mat := !![0, 0, 0; 0, 0, 1; 0, 0, 0]
    let C : Mat := !![0, 0, 0; 0, 0, 0; 1, 0, 0]
    refine ⟨A, B, C, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [A, B, C, omega, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.sub_apply, Fin.sum_univ_succ]
