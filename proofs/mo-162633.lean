import OMAStatements.S_mo_162633

open CategoryTheory CategoryTheory.Limits

/-- A two-element chain maps onto an upper edge of a diamond, and the full
subcategory on the two middle elements gives a comma category with one object. -/
theorem OMA.solution : type_of% @OMA.S_mo_162633.main := by
  intro h
  let : Category.{0} (Bool × Bool) := Preorder.smallCategory _
  let gc : GaloisConnection (Prod.snd : Bool × Bool → Bool) (fun b => (true, b)) := by
    intro x b
    change x.2 ≤ b ↔ x.1 ≤ true ∧ x.2 ≤ b
    exact ⟨fun hle => ⟨le_top, hle⟩, fun hle => hle.2⟩
  let p := gc.monotone_u.functor
  have := gc.adjunction.rightAdjoint_preservesLimits
  let P : ObjectProperty (Bool × Bool) := fun x => x = (true, false) ∨ x = (false, true)
  let a : P.FullSubcategory := ⟨(true, false), Or.inl rfl⟩
  let b : P.FullSubcategory := ⟨(false, true), Or.inr rfl⟩
  let T : Comma p P.ι := ⟨false, a, homOfLE (le_refl (true, false))⟩
  have hnot : ¬ (true ≤ false) := by decide
  -- adapted from `counter277774` in proofs/mo-277774.lean
  have hT : IsTerminal T := by
    refine IsTerminal.ofUniqueHom (fun X => ?_) (fun X f => ?_)
    · have hx : (true, X.left) ≤ X.right.obj := X.hom.le
      have ha : X.right.obj = (true, false) := by
        rcases X.right.property with ha | hb
        · exact ha
        · rw [hb] at hx
          exact (hnot hx.1).elim
      have hleft : X.left ≤ false := (ha ▸ hx).2
      have hright : X.right = a := ObjectProperty.FullSubcategory.ext ha
      exact ⟨hleft.hom, eqToHom hright, Subsingleton.elim _ _⟩
    · exact Comma.hom_ext _ _ (Subsingleton.elim _ _)
        (P.ι.map_injective (Subsingleton.elim _ _))
  have := h Bool (Bool × Bool) P.FullSubcategory p P.ι
    (inferInstance : PreservesFiniteLimits p) inferInstance inferInstance
  have f : b ⟶ a := (hT.isTerminalObj (Comma.snd p P.ι) T).from b
  have hle : (false, true) ≤ (true, false) := (P.ι.map f).le
  exact hnot hle.2
