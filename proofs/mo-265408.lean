import OMAStatements.S_mo_265408

theorem OMA.solution : type_of% @OMA.S_mo_265408.main := by
  intro R A I _ _ _ L
  exact ⟨{
    bracket := fun X Y t => L.bracket (X t) (Y t)
    anchor := fun X f t => L.anchor (X t) (f t)
    bracket_add_left := fun X Y Z => funext fun t => L.bracket_add_left (X t) (Y t) (Z t)
    bracket_add_right := fun X Y Z => funext fun t => L.bracket_add_right (X t) (Y t) (Z t)
    bracket_self := fun X => funext fun t => L.bracket_self (X t)
    jacobi := fun X Y Z => funext fun t => L.jacobi (X t) (Y t) (Z t)
    anchor_add_left := fun X Y r => funext fun t => L.anchor_add_left (X t) (Y t) (r t)
    anchor_smul_left := fun r s X => funext fun t => L.anchor_smul_left (r t) (s t) (X t)
    anchor_add_right := fun X r s => funext fun t => L.anchor_add_right (X t) (r t) (s t)
    anchor_mul_right := fun X r s => funext fun t => L.anchor_mul_right (X t) (r t) (s t)
    leibniz := fun X Y r => funext fun t => L.leibniz (X t) (Y t) (r t)
    anchor_bracket := fun X Y r => funext fun t => L.anchor_bracket (X t) (Y t) (r t)
  }, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
