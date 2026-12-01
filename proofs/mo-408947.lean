import OMAStatements.S_mo_408947

open OMA.S_mo_408947

/-- In the universal vertical preorder, every arrow belongs to both orthogonal
classes and every choice of middle objects is vertically functorial. With the
usual Boolean horizontal order, negating the source reverses the order of the
chosen middles for the cell between the two vertical identities. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408947.main) := by
  intro h
  let V : Bool → Bool → Prop := fun _ _ => True
  let H : Bool → Bool → Prop := (· ≤ ·)
  let K : Bool → Bool → Bool := fun a _ => !a
  have hV : CatRel V := ⟨fun _ => trivial, fun _ _ _ _ _ => trivial⟩
  have hH : CatRel H := ⟨le_refl, fun _ _ _ hab hbc => le_trans hab hbc⟩
  have hOFS : FunOFS V V V K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun _ _ _ => ⟨fun _ _ _ _ _ _ _ => trivial, fun _ => trivial⟩
    · exact fun _ _ _ => ⟨fun _ _ _ _ _ _ _ => trivial, fun _ => trivial⟩
    · exact fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩
    · exact fun _ _ _ _ _ _ _ _ => trivial
  have hMiddle : H (K false false) (K true true) :=
    h Bool V H V V K hV hH hOFS false false true true trivial trivial (by decide) (by decide)
  exact (by decide : ¬ (true ≤ false)) hMiddle
