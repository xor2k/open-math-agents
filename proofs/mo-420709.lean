import OMAStatements.S_mo_420709

/-!
Source: https://mathoverflow.net/questions/420709
Credit: @Kay0k1

Degree −1 algebra of the localized logarithm. Given localization q, the comparison equivalence e and logarithm L, compute the kernel as a pullback and the full image when q is surjective. No spectrum construction or calculation of q is assumed available from Lean.
-/

open OMA.S_mo_420709

theorem OMA.solution : type_of% @OMA.S_mo_420709.main := by
  intro P U V R _ _ _ _ q e L
  let f := L.comp (e.symm.toAddMonoidHom.comp q)
  have formula : ∀ x u, q x = e u → f x = L u := by
    intro x u h
    change L (e.symm (q x)) = L u
    rw [h, e.symm_apply_apply]
  refine ⟨f, ⟨formula, ?_, ?_⟩, ?_⟩
  · intro x
    constructor
    · exact fun h => ⟨e.symm (q x), h, e.apply_symm_apply _⟩
    · rintro ⟨u, hu, he⟩
      exact (formula x u he.symm).trans hu
  · intro h
    ext r
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm (q x), rfl⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨x, hx⟩ := h (e u)
      exact ⟨x, formula x u hx⟩
  · intro g hg
    ext x
    exact hg.1 x (e.symm (q x)) (e.apply_symm_apply _).symm
