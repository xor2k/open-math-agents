import OMAStatements.S_mo_502111

open CategoryTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_502111.main := by
  constructor
  · intro C D _ _ L R adj _ _
    constructor
    · intro h X
      exact ⟨L.obj X, adj.unit.app X, adj.unit_mono_of_L_faithful X⟩
    · intro h
      have (X : C) : Mono (adj.unit.app X) := by
        obtain ⟨Y, f, hf⟩ := h X
        let g := (adj.homEquiv X Y).symm f
        have hfactor : adj.unit.app X ≫ R.map g = f := by
          change adj.homEquiv X Y g = f
          exact (adj.homEquiv X Y).apply_symm_apply f
        exact mono_of_mono_fac hfactor
      exact adj.faithful_L_of_mono_unit_app
  · have : IsIso TopCat.adj₂.counit := by
      change IsIso (𝟙 (𝟭 (Type 0)))
      infer_instance
    let fullyFaithful := TopCat.adj₂.fullyFaithfulROfIsIsoCounit
    refine ⟨TopCat.trivial, ⟨TopCat.adj₂⟩, inferInstance,
      fullyFaithful.full, fullyFaithful.faithful, ?_⟩
    intro h
    let X := TopCat.trivial.obj Bool
    let Y := TopCat.discrete.obj Bool
    obtain ⟨f, hf⟩ := (forget TopCat).map_surjective (X := X) (Y := Y) (TypeCat.ofHom id)
    have hfun : (f : Bool → Bool) = id :=
      congrArg (fun g : Bool ⟶ Bool => (g : Bool → Bool)) hf
    have hc : Continuous[⊤, ⊥] (id : Bool → Bool) := hfun ▸ f.hom.continuous
    have hopen : IsOpen[⊤] ({true} : Set Bool) := by
      simpa only [Set.preimage_id] using
        @Continuous.isOpen_preimage Bool Bool ⊤ ⊥ id hc {true}
          (@isOpen_discrete Bool ⊥ (discreteTopology_bot Bool) {true})
    exact ((TopologicalSpace.isOpen_top_iff _).1 hopen).elim
      (Set.singleton_ne_empty true) (Set.singleton_ne_univ true)
