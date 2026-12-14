import OMAStatements.S_mo_429212

open unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_429212.main := by
  intro B F _ _
  dsimp only
  refine ⟨⟨?_⟩, ?_⟩
  · refine
      { toFun := fun x => (x.1.1, x.1.2.2)
        invFun := fun y => ⟨(y.1, (y.1 0, y.2)), rfl⟩
        left_inv := ?_
        right_inv := fun _ => rfl
        continuous_toFun := ?_
        continuous_invFun := ?_ }
    · intro x
      exact Subtype.ext (Prod.ext rfl (Prod.ext x.2 rfl))
    · exact (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    · refine Continuous.subtype_mk ?_ _
      exact continuous_fst.prodMk
        (((continuous_eval_const 0).comp continuous_fst).prodMk continuous_snd)
  · refine ⟨⟨fun x => x.1.1.prodMk (ContinuousMap.const I x.1.2.2), ?_⟩, ?_, ?_⟩
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (continuous_eval.comp
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
    · refine ⟨fun x t => rfl, fun x => ?_⟩
      exact Prod.ext x.2 rfl
    · intro x φ _ t
      rfl
