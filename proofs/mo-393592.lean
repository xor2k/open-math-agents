import OMAStatements.S_mo_393592

open OMA.S_mo_393592

universe u

private theorem packEval_eq_of_eqvGen {A B : Type u} {p q : Pack A B}
    (h : Relation.EqvGen packRel p q) : packEval p = packEval q := by
  induction h with
  | rel p q h =>
    obtain ⟨g, hg, hcode⟩ := h
    funext a
    exact (hcode p.2.1 a).trans (congrArg (fun x => q.2.2 x a) hg)
  | refl p => rfl
  | symm p q h ih => exact ih.symm
  | trans p q r hpq hqr ihpq ihqr => exact ihpq.trans ihqr

private theorem unitPack_packRel {A B : Type u} (p : Pack A B) :
    packRel (unitPack (packEval p)) p := by
  refine ⟨fun _ => p.2.1, rfl, ?_⟩
  intro x a
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_393592.main := by
  constructor
  · intro A B
    constructor
    · rintro ⟨E, hE, hcode⟩
      exact hcode hE
    · intro f
      exact ⟨True, True.intro, fun _ => f⟩
  · intro A B
    let e : Quotient (packSetoid A B) ≃ (A → B) :=
      { toFun := Quotient.lift packEval (fun _ _ h => packEval_eq_of_eqvGen h)
        invFun := fun f => Quotient.mk (packSetoid A B) (unitPack f)
        left_inv := by
          intro z
          refine Quotient.inductionOn z ?_
          intro p
          change Quotient.mk (packSetoid A B) (unitPack (packEval p)) =
            Quotient.mk (packSetoid A B) p
          apply Quotient.sound
          exact Relation.EqvGen.rel _ _ (unitPack_packRel p)
        right_inv := fun _ => rfl }
    exact ⟨e, fun _ => rfl, fun _ => rfl⟩
