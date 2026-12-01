import OMAStatements.S_mo_333751

theorem OMA.solution : type_of% @OMA.S_mo_333751.main := by
  intro k _ G _ _ V _ _ _ _
  let toLift (f : V →ₗ⁅k,G⁆ G) : OMA.S_mo_333751.Lift k G V :=
    ⟨f.toLinearMap.comp (LinearMap.snd k G V), by
      constructor
      · intro x
        change f 0 = 0
        exact map_zero f
      · intro x y m n
        change f (⁅x, n⁆ - ⁅y, m⁆) = ⁅x, f n⁆ - ⁅y, f m⁆
        rw [map_sub, f.map_lie, f.map_lie]⟩
  let fromLift (d : OMA.S_mo_333751.Lift k G V) : V →ₗ⁅k,G⁆ G :=
    { toLinearMap := d.val.comp (LinearMap.inr k G V)
      map_lie' := by
        intro x m
        change d.val (0, ⁅x, m⁆) = ⁅x, d.val (0, m)⁆
        simpa using d.property.2 x 0 0 m }
  refine ⟨⟨{ toFun := toLift, invFun := fromLift, left_inv := ?_, right_inv := ?_ }, ?_⟩, ?_⟩
  · intro f
    ext m
    rfl
  · intro d
    apply Subtype.ext
    apply LinearMap.ext
    rintro ⟨x, m⟩
    change d.val (0, m) = d.val (x, m)
    have h : (x, m) = (x, (0 : V)) + ((0 : G), m) := by simp
    rw [h, map_add, d.property.1 x, zero_add]
  · intro f x m
    rfl
  · exact leibniz_lie
