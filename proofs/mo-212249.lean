import OMAStatements.S_mo_212249

theorem OMA.solution : type_of% @OMA.S_mo_212249.main := by
  intro G E X _ _ _ _ _ _
  let Q := MulAction.orbitRel.Quotient G E
  let S := {f : C(E, X) // ∀ (g : G) (e : E), f (g • e) = f e}
  have hq : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G E)) :=
    MulAction.isOpenQuotientMap_quotientMk
  let q : C(E, Q) := ⟨_, hq.continuous⟩
  let pull : C(Q, X) → S := fun f => ⟨f.comp q, by
    intro g e
    apply congrArg f
    exact Quotient.sound (show MulAction.orbitRel G E (g • e) e from ⟨g, rfl⟩)⟩
  let descend : S → C(Q, X) := fun f =>
    ⟨Quotient.lift f.val (by
      intro a b hab
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab)
      exact f.property g b), by
      apply hq.continuous_comp_iff.mp
      exact f.val.continuous⟩
  refine ⟨{
    toFun := pull
    invFun := descend
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · intro f
    apply ContinuousMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    rfl
  · intro f
    apply Subtype.ext
    rfl
  · exact (ContinuousMap.continuous_precomp q).subtype_mk _
  · apply ContinuousMap.continuous_of_continuous_uncurry
    have hi : IsOpenQuotientMap (id : S → S) := .id
    apply (hi.prodMap hq).continuous_comp_iff.mp
    change Continuous (fun p : S × E => p.1.val p.2)
    exact continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
