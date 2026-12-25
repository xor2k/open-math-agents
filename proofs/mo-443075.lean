import OMAStatements.S_mo_443075

open OMA.S_mo_443075

theorem OMA.solution : type_of% @OMA.S_mo_443075.main := by
  intro K G V W E D _ _ _ _ _ _ _ _ _ _ e f ρ σ a b comp eqv
  let τ : G →* Module.End K V :=
    { toFun := fun g => e.symm.toLinearMap.comp ((ρ g).comp e.toLinearMap)
      map_one' := by
        apply LinearMap.ext
        intro v
        change e.symm (ρ 1 (e v)) = v
        rw [map_one]
        exact e.symm_apply_apply v
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro v
        change e.symm (ρ (g*h) (e v)) = e.symm (ρ g (e (e.symm (ρ h (e v)))))
        rw [e.apply_symm_apply, map_mul]
        rfl }
  have tr (g : G) (v : V) : e (τ g v) = ρ g (e v) := e.apply_symm_apply _
  refine ⟨τ, ⟨tr, ?_⟩, ?_⟩
  · intro g v
    apply f.injective
    rw [f.apply_symm_apply, comp, tr, eqv, comp]
  · intro ψ h
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro v
    apply e.injective
    exact (h.1 g v).trans (tr g v).symm
