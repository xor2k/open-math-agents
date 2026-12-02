import OMAStatements.S_mo_379473

open CategoryTheory OMA.S_mo_379473

theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  constructor
  · intro C _ x y f
    constructor
    · exact ⟨⟨x, Iso.refl x, f⟩, by simp⟩
    · intro p q
      constructor
      · intro h
        refine ⟨p.left.trans q.left.symm, ⟨by simp, ?_⟩, ?_⟩
        · rw [Iso.trans_assoc, ← h, Iso.self_symm_id_assoc]
        · intro a ha
          calc
            a = (a.trans q.left).trans q.left.symm := by simp
            _ = p.left.trans q.left.symm := by rw [ha.1]
      · rintro ⟨a, ha, _⟩
        rw [← ha.1, ← ha.2]
        simp
  · intro C D _ _ F x y p
    rw [Functor.mapIso_trans, Functor.mapIso_symm]
    rfl
