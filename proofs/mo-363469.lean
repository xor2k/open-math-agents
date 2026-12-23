import OMAStatements.S_mo_363469

open OMA.S_mo_363469

theorem OMA.solution : type_of% @OMA.S_mo_363469.main := by
  refine ⟨1, 2, by decide, by decide, ?_, ?_, ?_⟩
  · unfold cone
    apply isConnected_range
    fun_prop
  · intro t p q hpos hlt
    unfold lineDim
    split_ifs <;> omega
  · intro h
    let v : ℕ → ℕ → ℂ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
    have hv : homogeneous 1 2 1 v := by
      intro i j hij
      simp [v] at hij
      omega
    obtain ⟨u, _, hu⟩ := h.1 0 (by decide) v hv
    have hx := congrFun (congrFun hu 1) 0
    have hy := congrFun (congrFun hu 0) 1
    norm_num [eulerCup, v] at hx hy
    exact one_ne_zero (hx.symm.trans hy)
