import OMAStatements.S_mo_234749

open OMA.S_mo_234749

lemma OMA.mo_234749_expand (s t : ℝ) (A B C D : Matrix (Fin 2) (Fin 2) ℝ) :
    (s • A + t • C) * (s • B + t • D) =
      ((s * s) • (A * B) + (t * t) • (C * D)) +
        (s * t) • (A * D + C * B) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
  rw [mul_comm t s]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_234749.main := by
  intro A B C D hAB hCD
  constructor
  · intro h
    have hm := h (1 / 2)
    rw [OMA.mo_234749_expand, OMA.mo_234749_expand, hAB, hCD] at hm
    have hc := add_left_cancel hm
    have hs : (4 : ℝ) * ((1 - 1 / 2) * (1 / 2)) = 1 := by
      norm_num
    have hscaled := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => (4 : ℝ) • M) hc
    simpa only [smul_smul, hs, one_smul] using hscaled
  · intro h t
    rw [OMA.mo_234749_expand, OMA.mo_234749_expand, hAB, hCD, h]
