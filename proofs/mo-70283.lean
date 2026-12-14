import OMAStatements.S_mo_70283

open OMA.S_mo_70283

theorem OMA.solution : type_of% @OMA.S_mo_70283.main := by
  intro K _ D t f ht hf hDt
  have hg : G1 D t ≠ 0 := div_ne_zero hDt ht
  unfold Dt p1 p2 G2
  simp only [Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring
