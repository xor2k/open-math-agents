import OMAStatements.S_mo_511678

open OMA.S_mo_511678

theorem OMA.solution : type_of% @OMA.S_mo_511678.main := by
  intro G _
  let f : G →* Equiv.Perm G :=
    { toFun := fun g =>
        { toFun := fun x => g * x
          invFun := fun x => g⁻¹ * x
          left_inv := fun x => by simp [← mul_assoc]
          right_inv := fun x => by simp [← mul_assoc] }
      map_one' := by
        ext x
        change (1 : G) * x = x
        exact one_mul x
      map_mul' := fun g h => by
        ext x
        change (g * h) * x = g * (h * x)
        exact mul_assoc g h x }
  refine ⟨f, ?_⟩
  intro g h e
  have he := congrArg (fun p : Equiv.Perm G => p (1 : G)) e
  change g * 1 = h * 1 at he
  simpa only [mul_one] using he
