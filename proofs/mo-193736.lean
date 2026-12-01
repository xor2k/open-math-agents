import OMAStatements.S_mo_193736

open CategoryTheory CategoryTheory.Limits OMA.S_mo_193736

theorem OMA.solution : type_of% @OMA.S_mo_193736.main := by
  intro C _ D X Y Z geometric pr act π τ hπ hτ hOrbit
  let hπColimit : IsColimit (Cofork.ofπ π hπ.1) :=
    Cofork.IsColimit.ofExistsUnique fun s => hπ.2 s.pt s.π s.condition
  let hτColimit : IsColimit (Cofork.ofπ τ hτ.1) :=
    Cofork.IsColimit.ofExistsUnique fun s => hτ.2 s.pt s.π s.condition
  -- adapted from `isOpenMap_and_surjective_of_isRegularEpi` in proofs/mo-477752.lean
  let e : Y ≅ Z := IsColimit.coconePointUniqueUpToIso hπColimit hτColimit
  have hcomp : π ≫ e.hom = τ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hπColimit hτColimit WalkingParallelPair.one
  refine ⟨?_, e, hcomp, ?_⟩
  · intro T hT x y
    simpa only [← hcomp, Iso.cancel_iso_hom_right_assoc] using hOrbit T hT x y
  · intro e' he'
    apply Iso.ext
    exact Cofork.IsColimit.hom_ext hπColimit (he'.trans hcomp.symm)
