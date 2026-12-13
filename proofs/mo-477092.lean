import OMAStatements.S_mo_477092

theorem OMA.solution : type_of% @OMA.S_mo_477092.main := by
  intro k L _ _ _
  constructor
  · intro X
    letI : LieRing (X → L) :=
      { (inferInstance : AddCommGroup (X → L)) with
        bracket := fun f g x => ⁅f x, g x⁆
        add_lie := fun f g h => funext fun x => LieRing.add_lie (f x) (g x) (h x)
        lie_add := fun f g h => funext fun x => LieRing.lie_add (f x) (g x) (h x)
        lie_self := fun f => funext fun x => LieRing.lie_self (f x)
        leibniz_lie := fun f g h => funext fun x => LieRing.leibniz_lie (f x) (g x) (h x) }
    letI : LieAlgebra k (X → L) :=
      { (inferInstance : Module k (X → L)) with
        lie_smul := fun t f g => funext fun x => LieAlgebra.lie_smul t (f x) (g x) }
    refine ⟨inferInstance, inferInstance, fun _ _ _ => rfl, ?_⟩
    intro M _ _ _ _
    letI : LieRingModule (X → L) (X → M) :=
      { bracket := fun f m x => ⁅f x, m x⁆
        add_lie := fun f g m => funext fun x => LieRingModule.add_lie (f x) (g x) (m x)
        lie_add := fun f m n => funext fun x => LieRingModule.lie_add (f x) (m x) (n x)
        leibniz_lie := fun f g m => funext fun x => LieRingModule.leibniz_lie (f x) (g x) (m x) }
    letI : LieModule k (X → L) (X → M) :=
      { smul_lie := fun t f m => funext fun x => LieModule.smul_lie t (f x) (m x)
        lie_smul := fun t f m => funext fun x => LieModule.lie_smul t (f x) (m x) }
    exact ⟨inferInstance, inferInstance, fun _ _ _ => rfl⟩
  · intro A _ _
    exact ⟨inferInstance, inferInstance, fun _ _ _ _ => rfl⟩
