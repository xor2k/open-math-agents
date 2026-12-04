import OMAStatements.S_mo_470507
open OMA.S_mo_470507
open Set Filter
open scoped Topology

namespace OMA.Mo470507

structure DiscreteCantor where
  seq : ℕ → Fin 2

instance : TopologicalSpace DiscreteCantor := ⊥

instance : DiscreteTopology DiscreteCantor := ⟨rfl⟩

def forgetDiscrete : C(DiscreteCantor, ℕ → Fin 2) :=
  ⟨DiscreteCantor.seq, continuous_of_discreteTopology⟩

lemma homotopic_eq {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TotallyDisconnectedSpace B] {u v : C(A, B)} (h : u.Homotopic v) : u = v := by
  obtain ⟨H⟩ := h
  ext x
  let p : unitInterval → B := fun t => H (t, x)
  have hp : Continuous p := H.continuous.comp (continuous_id.prodMk continuous_const)
  have hs : (p '' univ).Subsingleton :=
    (isPreconnected_univ.image p hp.continuousOn).subsingleton
  have he : p 0 = p 1 := hs ⟨0, mem_univ _, rfl⟩ ⟨1, mem_univ _, rfl⟩
  simpa [p, H.apply_zero, H.apply_one] using he

lemma locallyConnected_tests (P : Type) [TopologicalSpace P] [LocallyConnectedSpace P] :
    Tests forgetDiscrete P := by
  constructor
  · intro g
    have hc (x : P) : (g '' connectedComponent x).Subsingleton :=
      ((isPreconnected_connectedComponent (x := x)).image g g.continuous.continuousOn).subsingleton
    let h : C(P, DiscreteCantor) :=
      ⟨fun x => ⟨g x⟩, by
        rw [continuous_def]
        intro U hU
        rw [isOpen_iff_mem_nhds]
        intro x hx
        refine Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))) ?_
        intro y hy
        have he : g y = g x := (hc x) ⟨y, hy, rfl⟩ ⟨x, mem_connectedComponent, rfl⟩
        change (⟨g y⟩ : DiscreteCantor) ∈ U
        rw [he]
        exact hx⟩
    exact ⟨h, ContinuousMap.Homotopic.refl g⟩
  · intro h j hj
    have he := homotopic_eq hj
    have hj' : h = j := by
      apply ContinuousMap.ext
      intro x
      have hx : (h x).seq = (j x).seq :=
        congrArg (fun k : C(P, ℕ → Fin 2) => k x) he
      apply (show Function.Injective DiscreteCantor.seq from by
        intro a b hab
        cases a
        cases b
        cases hab
        rfl)
      exact hx
    rw [hj']

lemma not_cantor_tests : ¬ Tests forgetDiscrete (ℕ → Fin 2) := by
  intro ht
  obtain ⟨g, hg⟩ := ht.1 (ContinuousMap.id _)
  have he := homotopic_eq hg
  let z : ℕ → Fin 2 := fun _ => 0
  let s : ℕ → ℕ → Fin 2 := fun n k => if n = k then 1 else 0
  have hs : Tendsto s atTop (𝓝 z) := by
    refine tendsto_pi_nhds.mpr (fun k => ?_)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [s, z, ne_of_gt hn]
  have hg' := (g.continuous.tendsto z).comp hs
  have hm : {g z} ∈ 𝓝 (g z) := (isOpen_discrete _).mem_nhds (mem_singleton _)
  have hev : ∀ᶠ n in atTop, g (s n) = g z := by
    have hmem := hg' hm
    change ∀ᶠ n in atTop, g (s n) ∈ {g z} at hmem
    simpa only [mem_singleton_iff] using hmem
  obtain ⟨n, hn⟩ := hev.exists
  have hf (x : ℕ → Fin 2) : DiscreteCantor.seq (g x) = x :=
    congrArg (fun k : C(ℕ → Fin 2, ℕ → Fin 2) => k x) he
  have hn' : s n = z := by
    simpa only [hf] using congrArg DiscreteCantor.seq hn
  have hbad : (1 : Fin 2) = 0 := by
    simpa [s, z] using congrFun hn' n
  exact (by decide : (1 : Fin 2) ≠ 0) hbad

end OMA.Mo470507

theorem OMA.solution : type_of% @OMA.S_mo_470507.main := by
  constructor
  · exact ⟨OMA.Mo470507.DiscreteCantor, ℕ → Fin 2, inferInstance, inferInstance,
      OMA.Mo470507.forgetDiscrete, OMA.Mo470507.locallyConnected_tests,
      ℕ → Fin 2, inferInstance, inferInstance, inferInstance, OMA.Mo470507.not_cantor_tests⟩
  · intro X Y _ _ f hX hY ht
    obtain ⟨KX, tX, cX, sX, iX, rX, hX⟩ := hX
    obtain ⟨KY, tY, cY, sY, iY, rY, hY⟩ := hY
    obtain ⟨h, hh⟩ := (ht KY).1 rY
    let g := h.comp iY
    have hfg : (f.comp g).Homotopic (ContinuousMap.id Y) := by
      exact (hh.comp (ContinuousMap.Homotopic.refl iY)).trans hY
    have hfr : (f.comp ((g.comp f).comp rX)).Homotopic (f.comp rX) := by
      exact (hfg.comp (ContinuousMap.Homotopic.refl f)).comp
        (ContinuousMap.Homotopic.refl rX)
    have hgr := (ht KX).2 ((g.comp f).comp rX) rX hfr
    refine ⟨g, ?_, hfg⟩
    exact ((ContinuousMap.Homotopic.refl (g.comp f)).comp hX).symm.trans
      ((hgr.comp (ContinuousMap.Homotopic.refl iX)).trans hX)
