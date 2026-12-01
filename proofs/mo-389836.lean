import OMAStatements.S_mo_389836

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

/-- The zero-object obstruction from Reid Barton's MathOverflow answer
(https://mathoverflow.net/a/10291) already applies to the single hom-set bijection at zero. -/
theorem OMA.solution : type_of% @OMA.S_mo_389836.main := by
  intro R _ _ C _ e _ h
  let M := ModuleCat.of R R
  let A := e.functor.obj M
  let Z := e.functor.obj (0 : ModuleCat R)
  have hZ := isZero_zero (ModuleCat R)
  have hInitial : IsInitial Z := hZ.isInitial.isInitialObj e.functor
  have hTerminal : IsTerminal Z := hZ.isTerminal.isTerminalObj e.functor
  obtain ⟨E, hE⟩ := h A A
  obtain ⟨bijection⟩ := hE Z
  have hom_eq (f g : Z ⨯ A ⟶ A) : f = g :=
    bijection.injective (hInitial.hom_ext _ _)
  have id_eq_zero : 𝟙 M = (0 : M ⟶ M) := by
    apply e.functor.map_injective
    have eq := hom_eq (prod.snd ≫ e.functor.map (𝟙 M))
      (prod.snd ≫ e.functor.map (0 : M ⟶ M))
    simpa only [prod.lift_snd_assoc, Category.id_comp] using
      congrArg (fun f => prod.lift (hTerminal.from A) (𝟙 A) ≫ f) eq
  exact one_ne_zero (show (1 : R) = 0 from
    congrArg (fun f : M ⟶ M => f.hom (1 : R)) id_eq_zero)
