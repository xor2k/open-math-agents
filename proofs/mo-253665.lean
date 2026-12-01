import OMAStatements.S_mo_253665

-- As Igor Khavkine observes in the MathOverflow discussion, the bracket depends on first derivatives.
theorem OMA.solution : type_of% @OMA.S_mo_253665.main := by
  intro h
  have hBracket := h (fun _ => 1) id (fun _ => 1) (fun _ => 0) 0
    contDiff_const contDiff_id contDiff_const contDiff_const rfl rfl
  simp [S_mo_253665.tangentBracket] at hBracket
