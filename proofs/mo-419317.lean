import OMAStatements.S_mo_419317

open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem OMA.solution : type_of% @OMA.S_mo_419317.main := by
  intro C _ _ ι c K L hK hL e
  let : ∀ i, Injective (K.homology i) := hK
  let : ∀ i, Projective (L.homology i) := hL
  let extend (i : ι) : K.X i ⟶ K.homology i :=
    Injective.factorThru (K.homologyπ i) (K.iCycles i)
  let lift (i : ι) : L.homology i ⟶ L.cycles i :=
    Projective.factorThru (𝟙 _) (L.homologyπ i)
  have hExtend (i : ι) : K.iCycles i ≫ extend i = K.homologyπ i :=
    Injective.comp_factorThru _ _
  have hLift (i : ι) : lift i ≫ L.homologyπ i = 𝟙 _ :=
    Projective.factorThru_comp _ _
  have hBoundary (i j : ι) : K.d i j ≫ extend j = 0 := by
    rw [← K.toCycles_i i j, Category.assoc, hExtend, toCycles_comp_homologyπ]
  let f : K ⟶ L :=
    { f := fun i => extend i ≫ (e i).hom ≫ lift i ≫ L.iCycles i
      comm' := fun i j _ => by
        simp only [Category.assoc, iCycles_d, comp_zero,
          reassoc_of% (hBoundary i j), zero_comp] }
  have hCycles (i : ι) :
      cyclesMap f i = K.homologyπ i ≫ (e i).hom ≫ lift i := by
    rw [← cancel_mono (L.iCycles i), cyclesMap_i]
    change K.iCycles i ≫ extend i ≫ (e i).hom ≫ lift i ≫ L.iCycles i = _
    simp only [Category.assoc, reassoc_of% (hExtend i)]
  have hHomology (i : ι) : homologyMap f i = (e i).hom := by
    rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, hCycles]
    simp only [Category.assoc, hLift, Category.comp_id]
  refine ⟨f, (quasiIso_iff f).mpr (fun i => ?_), hHomology⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, hHomology]
  infer_instance
