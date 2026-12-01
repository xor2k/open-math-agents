import OMAStatements.S_mo_202983

/-! Open-cover inclusions are jointly epimorphic in `TopCat`, so every representable
presheaf has local uniqueness. This is the joint epimorphy argument from Zhen Lin's
answer at https://math.stackexchange.com/questions/1235631. -/

open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_202983.main := by
  intro F X a b U hU hlocal hab ⟨M, ⟨e⟩⟩
  apply hab
  apply (e.app (op X)).toEquiv.injective
  change e.hom.app (op X) a = e.hom.app (op X) b
  apply TopCat.ext
  intro x
  let i : TopCat.of (U x) ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have heq : i ≫ e.hom.app (op X) a = i ≫ e.hom.app (op X) b := by
    change (yoneda.obj M).map i.op (e.hom.app (op X) a) =
      (yoneda.obj M).map i.op (e.hom.app (op X) b)
    simpa only [e.hom.naturality_apply] using
      congrArg (fun s => e.hom.app (op (TopCat.of (U x))) s) (hlocal x)
  exact congrArg (fun (f : TopCat.of (U x) ⟶ M) => f ⟨x, hU x⟩) heq
