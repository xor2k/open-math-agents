import OMAStatements.S_mo_123163

theorem OMA.solution : type_of% @OMA.S_mo_123163.main := by
  intro a b ha hb
  refine ⟨fun x y h => ?_, fun u v => by field_simp; ring⟩
  have := mul_nonneg ha.le (mul_self_nonneg y)
  have := mul_nonneg hb.le (mul_self_nonneg x)
  rcases h with h | h
  · nlinarith [mul_pos hb (mul_self_pos.2 h)]
  · nlinarith [mul_pos ha (mul_self_pos.2 h)]
