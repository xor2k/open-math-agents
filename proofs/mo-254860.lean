import OMAStatements.S_mo_254860

theorem OMA.solution : type_of% @OMA.S_mo_254860.main := by
  intro G K _ _ A χ _ b hb hEigen
  let e := LinearEquiv.smulOfNeZero K K b hb
  refine ⟨e.toLinearMap, e.bijective, ?_⟩
  intro g x
  change A.act g (b * x) = b * ((χ g : K) * A.act g x)
  rw [A.act_mulK, hEigen g, mul_comm (χ g : K) b, mul_assoc]
