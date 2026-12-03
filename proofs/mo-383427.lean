import OMAStatements.S_mo_383427

open OMA.S_mo_383427

theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x
  dsimp only
  have hExp : HasDerivAt (fun s : ℝ => Real.exp (-s))
      (Real.exp (-t) * (-1)) t :=
    (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  have hTimeArg : HasDerivAt (fun s : ℝ => (1 + x) * Real.exp (-s) - 1)
      ((1 + x) * (Real.exp (-t) * (-1))) t :=
    (hExp.const_mul (1 + x)).sub_const 1
  have hSpaceFactor : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
    (hasDerivAt_id x).const_add 1
  have hSpaceArg : HasDerivAt (fun y : ℝ => (1 + y) * Real.exp (-t) - 1)
      (Real.exp (-t)) x := by
    simpa only [one_mul] using (hSpaceFactor.mul_const (Real.exp (-t))).sub_const 1
  have hTime := hExp.mul ((hf _).comp t hTimeArg)
  have hSpace := hSpaceFactor.mul
    (((hf _).comp x hSpaceArg).const_mul (Real.exp (-t)))
  refine ⟨_, _, hTime, hSpace, ?_⟩
  simp only [Function.comp_apply]
  ring
