import OMAStatements.S_mo_337506

open OMA.S_mo_337506

namespace OMA_Helpers

open scoped unitInterval

noncomputable def uncurryClasses (X Y Z : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [LocallyCompactSpace Y] :
    HomotopyClasses X C(Y, Z) ≃ HomotopyClasses (X × Y) Z where
  toFun := Quot.lift (fun f => homotopyClass f.uncurry) (by
    rintro f g ⟨H⟩
    apply Quot.sound
    refine ⟨⟨H.toContinuousMap.uncurry.comp
      (Homeomorph.prodAssoc I X Y).symm, ?_, ?_⟩⟩
    · exact fun p => congrArg (fun k : C(Y, Z) => k p.2) (H.map_zero_left p.1)
    · exact fun p => congrArg (fun k : C(Y, Z) => k p.2) (H.map_one_left p.1))
  invFun := Quot.lift (fun f => homotopyClass f.curry) (by
    rintro f g ⟨H⟩
    apply Quot.sound
    refine ⟨⟨(H.toContinuousMap.comp
      (Homeomorph.prodAssoc I X Y)).curry, ?_, ?_⟩⟩
    · exact fun x => ContinuousMap.ext fun y => H.map_zero_left (x, y)
    · exact fun x => ContinuousMap.ext fun y => H.map_one_left (x, y))
  left_inv := by rintro ⟨f⟩; rfl
  right_inv := by rintro ⟨f⟩; rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_337506.main := by
  intro aj X _ _ _
  let u := OMA_Helpers.uncurryClasses X Circle Fredholm
  refine ⟨Equiv.subtypeEquiv (u.trans (aj.index (X × Circle))) ?_, fun f hf => rfl⟩
  intro b
  change postcompose evaluateLoop b = _ ↔
    PullsBack (circleSlice X) (aj.index (X × Circle) (u b)) (zeroClass X)
  rw [aj.index_pullback, ← aj.index_identity X, (aj.index X).injective.eq_iff]
  induction b using Quot.inductionOn with
  | _ f => rfl
