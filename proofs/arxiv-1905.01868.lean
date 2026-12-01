import OMAStatements.S_arxiv_1905_01868

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_01868.main := by
  intro B C E _ _ _ rest extend incl approx coassembly assembly hco ha X Y W e τ
  let extendFF := coassembly.fullyFaithfulROfIsIsoCounit
  let inclFF := assembly.fullyFaithfulLOfIsIsoUnit
  let transfer :
      (extend.obj (rest.obj X) ⟶ extend.obj (incl.obj (approx.obj (rest.obj Y)))) ≃
        (incl.obj W ⟶ rest.obj Y) :=
    extendFF.homEquiv.symm.trans <| e.symm.homFromEquiv.trans <|
      inclFF.homEquiv.symm.trans (assembly.homEquiv W (rest.obj Y)).symm
  have transfer_map (f : rest.obj X ⟶ incl.obj (approx.obj (rest.obj Y))) :
      transfer (extend.map f) = e.hom ≫ f ≫ assembly.counit.app (rest.obj Y) := by
    simp [transfer, Adjunction.homEquiv_counit, Category.assoc]
  have factor_iff (lift :
      extend.obj (rest.obj X) ⟶ extend.obj (incl.obj (approx.obj (rest.obj Y)))) :
      (coassembly.unit.app X ≫ lift ≫ extend.map (assembly.counit.app (rest.obj Y)) =
        τ ≫ coassembly.unit.app Y) ↔ transfer lift = e.hom ≫ rest.map τ := by
    obtain ⟨f, rfl⟩ := extendFF.map_surjective lift
    rw [transfer_map, ← extend.map_comp, ← coassembly.unit_naturality τ]
    change (coassembly.homEquiv X (rest.obj Y)) (f ≫ assembly.counit.app (rest.obj Y)) =
      (coassembly.homEquiv X (rest.obj Y)) (rest.map τ) ↔ _
    rw [(coassembly.homEquiv X (rest.obj Y)).injective.eq_iff, cancel_epi]
  simpa only [factor_iff] using transfer.bijective.existsUnique (e.hom ≫ rest.map τ)
