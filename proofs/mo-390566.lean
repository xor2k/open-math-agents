import OMAStatements.S_mo_390566

open OMA.S_mo_390566

lemma OMA.mo390566_length_le {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ↪o Q) : topLength (P := P) ≤ topLength (P := Q) := by
  unfold topLength
  refine iSup₂_le ?_
  intro n h
  obtain ⟨chain⟩ := h
  exact le_iSup₂
    (f := fun (m : ℕ) (_ : Nonempty (Fin (m + 1) ↪o Q)) => (m : ℕ∞))
    n ⟨RelEmbedding.trans chain e⟩

lemma OMA.mo390566_orbit_closure_subset {G X : Type*} [Monoid G] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] {r : G →* (X →ₗ[ℝ] X)}
    (W : ClosedInv r) {x : X} (hx : x ∈ W.1) :
    closure (Submodule.span ℝ (Set.range (fun g => r g x)) : Set X) ⊆ (W.1 : Set X) := by
  apply closure_minimal _ W.2.1
  have hspan : Submodule.span ℝ (Set.range (fun g => r g x)) ≤ W.1 := by
    apply Submodule.span_le.mpr
    rintro y ⟨g, rfl⟩
    exact W.2.2 g x hx
  exact hspan

theorem OMA.solution : type_of% @OMA.S_mo_390566.main := by
  intro G E V S groupG topologyG topologicalGroupG normE normSpaceE finiteE
    chartsG manifoldG normV normSpaceV completeV addS moduleS topologyS
  intro r s j _ hjContinuous hrContinuous hIntertwine _ A
    hAContinuous hLimitV hLimitS hOrbitV hOrbitS

  let restrictInv (W : ClosedInv r) : ClosedInv s := by
    refine ⟨W.1.comap j, W.2.1.preimage hjContinuous, ?_⟩
    intro g x hx
    change j (s g x) ∈ W.1
    rw [hIntertwine g x]
    exact W.2.2 g (j x) hx

  have restrictEmbedding : ClosedInv r ↪o ClosedInv s := by
    apply OrderEmbedding.ofMapLEIff restrictInv
    intro W T
    change W.1.comap j ≤ T.1.comap j ↔ W.1 ≤ T.1
    constructor
    · intro h v hv
      refine T.2.1.mem_of_tendsto (hLimitV v) (Filter.Eventually.of_forall ?_)
      intro n
      have hmem : A n v ∈ W.1.comap j :=
        OMA.mo390566_orbit_closure_subset W hv (hOrbitV n v)
      exact h hmem
    · exact Submodule.comap_mono

  have hActionContinuous (g : G) : Continuous (fun v : V => r g v) := by
    have hPair : Continuous (fun v : V => (g, v)) :=
      continuous_const.prodMk continuous_id
    exact hrContinuous.comp hPair

  let closeInv (U : ClosedInv s) : ClosedInv r := by
    refine ⟨(U.1.map j).topologicalClosure, (U.1.map j).isClosed_topologicalClosure, ?_⟩
    intro g v hv
    have hMaps : Set.MapsTo (fun y : V => r g y)
        (U.1.map j : Set V) (U.1.map j : Set V) := by
      intro y hy
      change y ∈ U.1.map j at hy
      change r g y ∈ U.1.map j
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact Submodule.mem_map.mpr ⟨s g x, U.2.2 g x hx, hIntertwine g x⟩
    change v ∈ closure (U.1.map j : Set V) at hv
    change r g v ∈ closure (U.1.map j : Set V)
    exact (hMaps.closure (hActionContinuous g)) hv

  have closeEmbedding : ClosedInv s ↪o ClosedInv r := by
    apply OrderEmbedding.ofMapLEIff closeInv
    intro U T
    change (U.1.map j).topologicalClosure ≤ (T.1.map j).topologicalClosure ↔ U.1 ≤ T.1
    constructor
    · intro h x hx
      have hxImage : j x ∈ U.1.map j := Submodule.mem_map_of_mem hx
      have hjx : j x ∈ (T.1.map j).topologicalClosure :=
        h ((U.1.map j).le_topologicalClosure hxImage)
      change j x ∈ closure (T.1.map j : Set V) at hjx
      refine T.2.1.mem_of_tendsto (hLimitS x) (Filter.Eventually.of_forall ?_)
      intro n
      have hMaps : Set.MapsTo (fun v : V => A n v)
          (T.1.map j : Set V) (T.1 : Set S) := by
        intro v hv
        change v ∈ T.1.map j at hv
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hv
        exact OMA.mo390566_orbit_closure_subset T hy (hOrbitS n y)
      exact (hMaps.closure_left (hAContinuous n) T.2.1) hjx
    · intro h
      exact Submodule.topologicalClosure_mono (Submodule.map_mono h)

  exact le_antisymm (OMA.mo390566_length_le restrictEmbedding)
    (OMA.mo390566_length_le closeEmbedding)
