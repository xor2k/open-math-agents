import OMAStatements.S_arxiv_2410_21057

open OMA.S_arxiv_2410_21057

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_21057.main := by
  intro P N _ _ _ _ _ _ _ _ γPlus γMinus hPlus hMinus F
  have memFixed (x : P × N) : x ∈ F ↔ x.1 = -γMinus x.2 ∧ x.2 = γPlus x.1 := by
    change (-(γMinus x.2), γPlus x.1) - x = 0 ↔
      x.1 = -γMinus x.2 ∧ x.2 = γPlus x.1
    rw [sub_eq_zero]
    constructor
    · intro h
      exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    · rintro ⟨hp, hn⟩
      exact Prod.ext hp.symm hn.symm
  have memPlus (x : P × N) : x ∈ F ↔ x.2 = γPlus x.1 := by
    rw [memFixed]
    refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
    rw [h, hPlus, neg_neg]
  have memMinus (x : P × N) : x ∈ F ↔ x.1 = -γMinus x.2 := by
    rw [memFixed]
    refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
    rw [h, map_neg, hMinus, neg_neg]
  let πPlus : F ≃ₗ[ℝ] P :=
    { toFun := fun x ↦ x.val.1
      invFun := fun p ↦ ⟨(p, γPlus p), (memPlus _).2 rfl⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext rfl ((memPlus x.val).1 x.property).symm)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let πMinus : F ≃ₗ[ℝ] N :=
    { toFun := fun x ↦ x.val.2
      invFun := fun n ↦ ⟨(-γMinus n, n), (memMinus _).2 rfl⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext ((memMinus x.val).1 x.property).symm rfl)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨Set.ext memPlus, Set.ext memMinus, πPlus, πMinus, fun _ ↦ rfl, fun _ ↦ rfl⟩
