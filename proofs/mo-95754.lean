import OMAStatements.S_mo_95754
open OMA.S_mo_95754
open Bundle Set
abbrev H95754 := ↥(lp (fun _ : ℕ => ℝ) 2)
open Topology
abbrev B95754 := AddCircle (1 : ℝ)
abbrev D95754 := ↥(AddSubgroup.zmultiples (1 : ℝ))
abbrev p95754 : ℝ → B95754 := QuotientAddGroup.mk
lemma secondCountable95754 : SecondCountableTopology H95754 := by
  classical
  let v : ℕ → H95754 := fun i => lp.single 2 i 1
  let g (s : Finset ℕ) (u : s → ℝ) : H95754 := ∑ i : s, u i • v i
  let f (z : Σ s : Finset ℕ, s → ℚ) : H95754 :=
    g z.1 (fun i => (z.2 i : ℝ))
  have hg (s : Finset ℕ) : Continuous (g s) := by
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
  have hd : DenseRange f := by
    intro x
    have hs (s : Finset ℕ) : (∑ i ∈ s, lp.single 2 i (x i)) ∈ closure (range f) := by
      let r : (s → ℚ) → (s → ℝ) := fun q i => (q i : ℝ)
      have hr : DenseRange r := DenseRange.piMap (fun _ => Rat.denseRange_cast)
      have hsub : closure (range r) ⊆ g s ⁻¹' closure (range f) := by
        apply closure_minimal _ (isClosed_closure.preimage (hg s))
        rintro _ ⟨q, rfl⟩
        exact subset_closure (mem_range_self (f := f) ⟨s, q⟩)
      have h := hsub (hr (fun i => x i.1))
      change g s (fun i => x i.1) ∈ closure (range f) at h
      convert h using 1
      unfold g
      rw [← Finset.sum_attach s]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [v]
      ext j
      by_cases hj : (i : ℕ) = j <;> simp [lp.single_apply, hj]
    have hsum : HasSum (fun i => lp.single 2 i (x i)) x :=
      lp.hasSum_single (by norm_num) x
    exact isClosed_closure.mem_of_tendsto hsum (Filter.Eventually.of_forall hs)
  let : TopologicalSpace.SeparableSpace H95754 := ⟨⟨range f, countable_range f, hd⟩⟩
  exact UniformSpace.secondCountable_of_separable _
lemma infiniteDim95754 : ¬ FiniteDimensional ℝ H95754 := by
  classical
  intro hi
  let := hi
  have hind : LinearIndependent ℝ (fun i : ℕ => (lp.single 2 i 1 : H95754)) := by
    rw [linearIndependent_iff']
    intro s g h i hi
    have hh := congrArg (fun x : H95754 => x i) h
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_zero, Pi.zero_apply] at hh
    rw [Finset.sum_eq_single i] at hh
    · simpa [lp.single_apply] using hh
    · intro j _ hji
      simp [lp.single_apply, hji]
    · exact fun h => (h hi).elim
  let : Finite ℕ := hind.finite
  exact not_finite ℕ
lemma cover95754 : IsCoveringMap p95754 := AddCircle.isCoveringMap_coe 1
lemma surj95754 : Function.Surjective p95754 := QuotientAddGroup.mk_surjective

noncomputable def sheet95754 (b : B95754) :
    ↥(p95754 ⁻¹' ({b} : Set B95754)) ≃ₜ D95754 := by
  classical
  let a := Classical.choose (surj95754 b)
  have ha : p95754 a = b := Classical.choose_spec (surj95754 b)
  let : DiscreteTopology ↥(p95754 ⁻¹' ({b} : Set B95754)) := (cover95754 b).1
  let p : ℝ →+ B95754 := QuotientAddGroup.mk' _
  have hp (x : ℝ) : p x = p95754 x := rfl
  have hz (x : ℝ) : p x = 0 ↔ x ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    exact QuotientAddGroup.eq_zero_iff _
  apply Equiv.toHomeomorphOfDiscrete
  refine
    { toFun := fun x => ⟨x.1 - a, ?_⟩
      invFun := fun x => ⟨x.1 + a, ?_⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.1 a)
      right_inv := fun x => Subtype.ext (add_sub_cancel_right x.1 a) }
  · apply (hz _).mp
    have hx : p95754 x.1 = b := x.2
    rw [map_sub, hp, hp, hx, ha, sub_self]
  · have hx : p (x : ℝ) = 0 := (hz _).mpr x.2
    change p95754 (x.1 + a) = b
    rw [← hp, map_add, hx, zero_add, hp, ha]

lemma bundle95754 (b : B95754) :
    ∃ e : Trivialization (D95754 × H95754) (p95754 ∘ (Prod.fst : ℝ × H95754 → ℝ)),
      b ∈ e.baseSet := by
  classical
  let : Nonempty ↥(p95754 ⁻¹' ({b} : Set B95754)) :=
    let ⟨a, ha⟩ := surj95754 b
    ⟨⟨a, ha⟩⟩
  let e := (cover95754 b).toTrivialization
  let h := (Homeomorph.prodAssoc B95754 _ H95754).trans
    ((Homeomorph.refl B95754).prodCongr ((sheet95754 b).prodCongr (Homeomorph.refl H95754)))
  let t := (e.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl H95754)).transHomeomorph h
  have hs : t.source = (p95754 ∘ (Prod.fst : ℝ × H95754 → ℝ)) ⁻¹' e.baseSet := by
    change ((e.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl H95754)).transHomeomorph h).source = _
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.prod_source, e.source_eq]
    ext x
    simp [Function.comp_def]
  refine ⟨{ toOpenPartialHomeomorph := t
            baseSet := e.baseSet
            open_baseSet := e.open_baseSet
            source_eq := hs
            target_eq := ?_
            proj_toFun := ?_ }, (cover95754 b).mem_toTrivialization_baseSet⟩
  · change ((e.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl H95754)).transHomeomorph h).target = _
    rw [OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.prod_target, e.target_eq]
    ext x
    simp [h]
    rfl
  · intro x hx
    change (e x.1).1 = p95754 x.1
    apply e.proj_toFun
    rw [hs] at hx
    rw [e.source_eq]
    exact hx

noncomputable abbrev fiberCharts95754 : ChartedSpace H95754 (D95754 × H95754) := by
  classical
  let chart (d : D95754) : OpenPartialHomeomorph (D95754 × H95754) H95754 := by
    let f : H95754 → D95754 × H95754 := fun x => (d, x)
    have he : IsOpenEmbedding f := by
      have hr : range f = {d} ×ˢ (univ : Set H95754) := by
        ext ⟨y, x⟩
        simp [f, eq_comm]
      refine ⟨?_, ?_⟩
      · exact IsEmbedding.of_leftInverse (show Function.LeftInverse Prod.snd f from fun _ => rfl)
          continuous_snd (continuous_const.prodMk continuous_id)
      · rw [hr]
        exact (isOpen_discrete _).prod isOpen_univ
    exact he.toOpenPartialHomeomorph.symm
  refine
    { atlas := univ
      chartAt := fun x => chart x.1
      mem_chart_source := ?_
      chart_mem_atlas := fun _ => mem_univ _ }
  intro x
  simp only [chart, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact ⟨x.2, rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95754.main) := by
  classical
  intro claim
  let : SecondCountableTopology H95754 := secondCountable95754
  let : ChartedSpace ℝ B95754 := cover95754.isLocalHomeomorph.chartedSpace surj95754
  let : ChartedSpace H95754 (D95754 × H95754) := fiberCharts95754
  have hp : Continuous p95754 := cover95754.isLocalHomeomorph.continuous
  obtain ⟨h, _⟩ := claim ℝ H95754 B95754 (D95754 × H95754) (ℝ × H95754)
    (p95754 ∘ Prod.fst) infiniteDim95754 (hp.comp continuous_fst)
    (fun b => by
      obtain ⟨a, ha⟩ := surj95754 b
      exact ⟨(a, 0), ha⟩) bundle95754
  let q : ℝ × H95754 → D95754 := fun x => (h x).2.1
  have hq : Continuous q := h.continuous.snd.fst
  have hqs : Function.Surjective q := fun d => by
    obtain ⟨x, hx⟩ := h.surjective (0, (d, 0))
    exact ⟨x, congrArg (fun y : B95754 × (D95754 × H95754) => y.2.1) hx⟩
  have hc : IsPreconnected (univ : Set D95754) := by
    rw [← hqs.range_eq, ← image_univ]
    exact isPreconnected_univ.image q hq.continuousOn
  let d : D95754 := ⟨1, ⟨1, one_zsmul _⟩⟩
  have hz : (0 : D95754) = d := hc.subsingleton (mem_univ _) (mem_univ _)
  have he : (0 : ℝ) = 1 := congrArg Subtype.val hz
  exact zero_ne_one he
