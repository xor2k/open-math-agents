import OMAStatements.S_mo_482270

open OMA.S_mo_482270

theorem OMA.solution : type_of% @OMA.S_mo_482270.main := by
  classical
  let read {X Y : Type} {x0 : X} (f : ActiveMap X (Option Y) x0 none)
      (x : {x : X // x ≠ x0}) : Y :=
    (f.toFun x.val).get (Option.isSome_iff_ne_none.mpr fun h => x.property (f.active _ h))
  have spec {X Y : Type} {x0 : X} (f : ActiveMap X (Option Y) x0 none)
      (x : {x : X // x ≠ x0}) : f.toFun x.val = some (read f x) :=
    (Option.some_get _).symm
  let extend {X Y : Type} {x0 : X} (g : {x : X // x ≠ x0} → Y) :
      ActiveMap X (Option Y) x0 none :=
    { toFun := fun x => if h : x = x0 then none else some (g ⟨x, h⟩)
      map_pt := by simp
      active := by
        intro x hx
        by_cases h : x = x0
        · exact h
        · simp [h] at hx }
  have extMap {X Y : Type} {x0 : X} (f g : ActiveMap X (Option Y) x0 none)
      (h : f.toFun = g.toFun) : f = g := by
    cases f
    cases g
    cases h
    rfl
  refine ⟨fun X Y x0 => ⟨read, extend, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro f
    apply extMap
    funext x
    by_cases h : x = x0
    · subst x
      simp [extend, f.map_pt]
    · exact (dif_neg h).trans (spec f ⟨x, h⟩).symm
  · intro g
    funext x
    apply Option.some.inj
    exact (spec (extend g) x).symm.trans (dif_neg x.property)
  · intro X Y x0 f x
    exact spec f x
  · intro X Y Z x0 g f
    funext x
    apply Option.some.inj
    refine (spec (compActive (optionMapActive g) f) x).symm.trans ?_
    exact congrArg (Option.map g) (spec f x)
  · intro X₁ X₂ Y x₁ x₂ h f
    rfl
