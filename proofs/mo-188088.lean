import OMAStatements.S_mo_188088

/-!
Source: https://mathoverflow.net/questions/188088
Credit: @Kay0k1

Generator word construction for curves in a specified orbit. Given a transport word and an equivariant twist assignment, output the explicit conjugated list and prove its product. No orbit search.
-/

theorem OMA.solution : type_of% @OMA.S_mo_188088.main := by
  intro G C _ _ T h a w
  have aux : (w.reverse.map (fun g => g⁻¹)).prod = w.prod⁻¹ := by
    induction w with
    | nil => simp
    | cons g w ih => simp only [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
  rw [List.prod_append, List.prod_append, aux, h]
  simp
