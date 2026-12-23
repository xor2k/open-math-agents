import OMAStatements.S_mo_126393

open OMA.S_mo_126393 Module LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_126393.main := by
  have step : ∀ x y u v r, Step x y u v r →
      (r = 0 ∧ u = x + 1 ∧ v = y) ∨ (r = 1 ∧ u = x ∧ v + 1 = y) := by
    intro x y u v r h
    cases h with
    | attach i δ j q hi h₁ h₂ h₃ hq =>
      have hb := δ.finrank_range_add_finrank_ker
      have hr := j.finrank_range_add_finrank_ker
      have hc := q.finrank_range_add_finrank_ker
      rw [← h₁, LinearMap.finrank_range_of_inj hi] at hb
      rw [← h₂, Module.finrank_self] at hr
      rw [← h₃, LinearMap.range_eq_top.mpr hq, finrank_top] at hc
      omega
  refine ⟨step, ?_⟩
  intro e o t x y h
  induction h with
  | empty => simp
  | even _ hs ih =>
    have := step _ _ _ _ _ hs
    omega
  | odd _ hs ih =>
    have := step _ _ _ _ _ hs
    omega
