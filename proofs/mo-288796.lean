import OMAStatements.S_mo_288796

open OMA.S_mo_288796

theorem OMA.solution : type_of% @OMA.S_mo_288796.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨{
      toFun := fun x => x.val
      invFun := fun z => ⟨z, rfl⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }⟩
  · refine ⟨{
      toFun := fun x => x.val
      invFun := fun p => ⟨p, rfl⟩
      left_inv := fun x => by ext <;> rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }⟩
  · refine ⟨{
      toFun := fun x => x.val.1
      invFun := fun z => ⟨(z, 0), by change conjInv (z, 0) = (z, 0); simp [conjInv]⟩
      left_inv := fun x => by
        have h := congrArg Prod.snd x.property
        change -x.val.2 = x.val.2 at h
        have h0 : x.val.2 = 0 := by omega
        ext
        · rfl
        · exact h0.symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }⟩
  · refine ⟨{
      toFun := fun M => (M.val 0 0, M.val 0 1, M.val 1 1)
      invFun := fun t => ⟨!![t.1, t.2.1; t.2.1, t.2.2], by
        ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
      left_inv := fun M => by
        have h01 : M.val 1 0 = M.val 0 1 := by
          have h := congrFun (congrFun M.property 0) 1
          exact h
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01]
      right_inv := fun t => by simp
      map_add' := fun M N => by rfl }⟩
