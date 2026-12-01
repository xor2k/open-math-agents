import OMAStatements.S_mo_177252

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_177252.main := by
  intro H F hF X Y u v hsplit p
  have hcomp : H.map u.left.op ≫ H.map v.left.op = 𝟙 (H.obj (Opposite.op Y.left)) := by
    rw [← H.map_comp, ← op_comp, hsplit, op_id, H.map_id]
  have hleft (y : H.obj (Opposite.op Y.left)) :
      H.map v.left.op (H.map u.left.op y) = y := by
    simpa only [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] using
      congrArg (fun f : H.obj (Opposite.op Y.left) ⟶ H.obj (Opposite.op Y.left) => f y) hcomp
  ext z
  rw [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, hF u p y hy⟩
  · rintro ⟨⟨y, rfl⟩, hz⟩
    refine ⟨H.map v.left.op (H.map u.left.op y), hF v p _ hz, ?_⟩
    rw [hleft]
