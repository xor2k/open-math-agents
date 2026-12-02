import OMAStatements.S_mo_498032

open CategoryTheory

/-- A compatible family indexed by arrows into `X` is determined by its value at `𝟙 X`. -/
theorem OMA.solution : type_of% @OMA.S_mo_498032.main := by
  intro C _ X F
  refine ⟨{
    toFun := fun η => η.app (Opposite.op X) (𝟙 X)
    invFun := fun x => { app Y := ↾fun f => F.map f.op x }
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro η
    ext Y f
    simp [← NatTrans.naturality_apply]
  · intro x
    simp
