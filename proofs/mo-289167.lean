import OMAStatements.S_mo_289167

open CategoryTheory Topology

theorem OMA.solution : type_of% @OMA.S_mo_289167.main := by
  intro R _ _ _ _ ⟨e⟩
  -- The discrete and product topologies on the same countable power give
  -- a continuous linear bijection whose inverse is discontinuous.
  let X : TopModuleCat R := by
    letI : TopologicalSpace (ℕ → R) := ⊥
    letI : DiscreteTopology (ℕ → R) := discreteTopology_bot _
    letI : ContinuousAdd (ℕ → R) := ⟨continuous_of_discreteTopology⟩
    letI : ContinuousSMul R (ℕ → R) := ⟨continuous_of_discreteTopology⟩
    exact TopModuleCat.of R (ℕ → R)
  let Y : TopModuleCat R := TopModuleCat.of R (ℕ → R)
  let f : X ⟶ Y := ConcreteCategory.ofHom (X := X) (Y := Y)
    (@ContinuousLinearMap.mk R R _ _ (RingHom.id R) X X.topologicalSpace _
      Y Y.topologicalSpace _ _ _ LinearMap.id continuous_bot)
  have : Mono f := ConcreteCategory.mono_of_injective f (fun _ _ h => h)
  have : Epi f := ConcreteCategory.epi_of_surjective f (fun x => ⟨x, rfl⟩)
  have : IsIso (e.functor.map f) := isIso_of_mono_of_epi _
  have : IsIso f := isIso_of_reflects_iso f e.functor
  have hinv (x : Y) : (inv f).hom x = x :=
    congrArg (fun g : Y ⟶ Y => g.hom x) (IsIso.inv_hom_id f)
  have hcont : Continuous[Y.topologicalSpace, X.topologicalSpace] (fun x : Y => (show X from x)) := by
    rw [← funext hinv]
    exact @ContinuousLinearMap.cont R R _ _ (RingHom.id R) Y Y.topologicalSpace _
      X X.topologicalSpace _ _ _ (inv f).hom
  have hdiscrete : IsOpen[X.topologicalSpace] ({0} : Set X) := trivial
  have hopen : IsOpen ({0} : Set (ℕ → R)) :=
    @IsOpen.preimage Y X Y.topologicalSpace X.topologicalSpace _ hcont _ hdiscrete
  obtain ⟨I, hI⟩ := exists_finset_piecewise_mem_of_mem_nhds
    (hopen.mem_nhds (Set.mem_singleton 0)) (fun _ => (1 : R))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset I
  have hzero : I.piecewise (0 : ℕ → R) (fun _ => 1) = 0 := Set.mem_singleton_iff.mp hI
  have hcoord := congrFun hzero n
  simp [Finset.piecewise, hn] at hcoord
