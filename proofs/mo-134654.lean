import OMAStatements.S_mo_134654

open CategoryTheory OMA.S_mo_134654

theorem OMA.solution : type_of% @OMA.S_mo_134654.main := by
  intro E X x
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let r := res E X x
  let s := (E.map p.op).hom
  have hp : incl X x ≫ p = 𝟙 pt := by
    ext y
  have hrs (b : E.obj (.op pt)) : r (s b) = b := by
    change (E.map p.op ≫ E.map (incl X x).op).hom b = b
    rw [← E.map_comp, ← op_comp, hp, op_id, E.map_id]
    rfl
  constructor
  · have hker (a : E.obj (.op X)) : a - s (r a) ∈ r.ker := by
      exact AddMonoidHom.mem_ker.mpr (by rw [map_sub, hrs, sub_self])
    let e : E.obj (.op X) ≃+ r.ker × E.obj (.op pt) :=
      { toFun := fun a => (⟨a - s (r a), hker a⟩, r a)
        invFun := fun b => (b.1 : E.obj (.op X)) + s b.2
        left_inv := fun a => sub_add_cancel a (s (r a))
        right_inv := by
          intro b
          have hb : r (b.1 : E.obj (.op X)) = 0 := AddMonoidHom.mem_ker.mp b.1.property
          have hrb : r ((b.1 : E.obj (.op X)) + s b.2) = b.2 := by
            rw [map_add, hb, hrs, zero_add]
          apply Prod.ext
          · apply Subtype.ext
            change (b.1 : E.obj (.op X)) + s b.2 - s (r ((b.1 : E.obj (.op X)) + s b.2)) =
              (b.1 : E.obj (.op X))
            rw [hrb, add_sub_cancel_right]
          · exact hrb
        map_add' := by
          intro a b
          apply Prod.ext
          · apply Subtype.ext
            change a + b - s (r (a + b)) = a - s (r a) + (b - s (r b))
            rw [map_add r, map_add s, add_sub_add_comm]
          · exact map_add r a b }
    exact ⟨e, fun _ => rfl⟩
  · have hi : incl pt PUnit.unit = 𝟙 pt := by
      ext y
    have hr (a : E.obj (.op pt)) : res E pt PUnit.unit a = a := by
      unfold res
      rw [hi, op_id, E.map_id]
      rfl
    have hzero (a : (res E pt PUnit.unit).ker) : a = 0 := by
      apply Subtype.ext
      change (a : E.obj (.op pt)) = 0
      simpa only [hr] using AddMonoidHom.mem_ker.mp a.property
    exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
