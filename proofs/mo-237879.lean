import OMAStatements.S_mo_237879

open KaehlerDifferential

theorem OMA.solution : type_of% @OMA.S_mo_237879.main := by
  intro A V F _ _ _ _ _ _ act pair geom h w l
  let Z := act.symm (linearMapEquivDerivation ℝ A l)
  let evaluated := (Module.Dual.eval A V Z).comp (pair.toLinearMap.comp geom)
  have heq : evaluated = l := by
    apply (linearMapEquivDerivation ℝ A).injective
    ext f
    change pair (geom (D ℝ A f)) Z = (linearMapEquivDerivation ℝ A l) f
    rw [h, show act Z = linearMapEquivDerivation ℝ A l from act.apply_symm_apply _]
  exact LinearMap.congr_fun heq w
