import OMAStatements.S_mo_404972

theorem OMA.solution : type_of% @OMA.S_mo_404972.main := by
  intro R _ _
  -- Finite products of finite étale algebras are finite étale.
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro x y h
    exact congrFun h false
  · intro h
    obtain ⟨x, hx⟩ := h (fun b => if b then 1 else 0)
    have hzero : x = 0 := congrFun hx false
    have hone : x = 1 := congrFun hx true
    exact zero_ne_one (hzero.symm.trans hone)
