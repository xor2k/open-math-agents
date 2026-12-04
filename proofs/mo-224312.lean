import OMAStatements.S_mo_224312

open OMA.S_mo_224312
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_224312.main := by
  intro C hC Ω hHeyting hsup N repr repr_natural
  let n : InternalNucleus Ω Ω :=
    { op := fun f q => f ⊔ q
      naturality := by
        intro Y Z f g q
        exact hsup g f q
      inflation := by
        intro Y f q
        exact le_sup_right
      idempotence := by
        intro Y f q
        rw [← sup_assoc, sup_idem]
      meet := by
        intro Y f q r
        exact sup_inf_left f q r }
  refine ⟨(repr Ω).symm n, ?_⟩
  intro X Y p f q
  rw [repr_natural, (repr Ω).apply_symm_apply n] <;> rfl
