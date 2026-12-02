import OMAStatements.S_mo_282722

theorem OMA.solution : type_of% @OMA.S_mo_282722.main := by
  intro p _ σ τ h
  have hAlg : σ.toAlgHom = τ.toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (Polynomial.SplittingField.adjoin_rootSet p)
    intro x hx
    let r : p.rootSet p.SplittingField := ⟨x, hx⟩
    let e := Polynomial.Gal.rootsEquivRoots p ℂ
    have hr := congrArg (fun π : Equiv.Perm (p.rootSet ℂ) => π (e r)) h
    change e (σ • e.symm (e r)) = e (τ • e.symm (e r)) at hr
    rw [e.symm_apply_apply r] at hr
    exact congrArg Subtype.val (e.injective hr)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hAlg x
