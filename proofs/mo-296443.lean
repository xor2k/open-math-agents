import OMAStatements.S_mo_296443

open OMA.S_mo_296443

theorem OMA.solution : type_of% @OMA.S_mo_296443.main := by
  rintro ⟨e, he⟩
  let χ : H (L × L) :=
    (Int.castAddHom ℂ).comp ((AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd L L))
  have h := congrArg (fun ψ : H (L × L) => ψ ((1, 0), (0, 0)))
    (e.injective (he χ))
  change ((1 : ℤ) : ℂ) = ((0 : ℤ) : ℂ) at h
  simp at h
