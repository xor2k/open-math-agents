import OMAStatements.S_mo_291564

open OMA.S_mo_291564

theorem OMA.solution : type_of% @OMA.S_mo_291564.main := by
  intro L V _ _ _ _ d X Y Z S hc
  letI : LieRing (Module.End ℝ V) := LieRing.ofAssociativeRing
  refine ⟨UniversalEnvelopingAlgebra.lift ℝ d,
    UniversalEnvelopingAlgebra.lift_ι_apply ℝ d, ?_⟩
  intro v hv
  rw [map_add, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
  refine ⟨rfl, ?_⟩
  have e := congrArg (fun T : Module.End ℝ V => T v) hc.eq
  change S ((d X * d Y + d Z) v) = (d X * d Y + d Z) (S v) at e
  rwa [hv] at e
