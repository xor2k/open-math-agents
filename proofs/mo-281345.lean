import OMAStatements.S_mo_281345

open Set
open scoped ContDiff

namespace OMA.Mo281345
open OMA.S_mo_281345

private abbrev Q := EuclideanQuadrant 1

private def slice (i : ℕ) : OpenPartialHomeomorph (ℕ × Q) Q where
  toPartialEquiv := {
    toFun := Prod.snd
    invFun := fun x => (i, x)
    source := {p | p.1 = i}
    target := univ
    map_source' := fun _ _ => mem_univ _
    map_target' := fun _ _ => rfl
    left_inv' := by
      rintro ⟨j, x⟩ (hj : j = i)
      subst j
      rfl
    right_inv' := fun _ _ => rfl }
  open_source := (isOpen_discrete ({i} : Set ℕ)).preimage continuous_fst
  open_target := isOpen_univ
  continuousOn_toFun := continuous_snd.continuousOn
  continuousOn_invFun := (continuous_const.prodMk continuous_id).continuousOn

private instance : ChartedSpace Q (ℕ × Q) where
  atlas := range slice
  chartAt p := slice p.1
  mem_chart_source _ := rfl
  chart_mem_atlas p := mem_range_self p.1

private instance : IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ (ℕ × Q) := by
  have : HasGroupoid (ℕ × Q) (contDiffGroupoid ∞ (modelWithCornersEuclideanQuadrant 1)) := by
    constructor
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    let e := (slice i).symm.trans (slice j)
    change e ∈ contDiffGroupoid ∞ (modelWithCornersEuclideanQuadrant 1)
    apply StructureGroupoid.mem_of_eqOnSource _
      (ofSet_mem_contDiffGroupoid e.open_source)
    exact ⟨rfl, fun _ _ => rfl⟩
  exact IsManifold.mk' _ _ _

private theorem region_preconnected {n : ℕ} (c : Cell n) : IsPreconnected c.region := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb hab
  obtain ⟨u, hu, hsu, hxu⟩ := hx
  obtain ⟨v, hv, hsv, hyv⟩ := hy
  refine ⟨fun i => a * u i + b * v i, ?_, ?_, ?_⟩
  · intro i
    rcases ha.eq_or_lt with rfl | ha'
    · have h : b = 1 := by linarith
      simpa [h] using hv i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hu i)) (mul_nonneg hb (hv i).le)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsu, hsv]
    simpa using hab
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hxu, hyv]

private theorem no_homeomorph {n k : ℕ} (c : Fin k → Cell n) :
    ¬ Nonempty ((ℕ × Q) ≃ₜ carrier c) := by
  classical
  rintro ⟨e⟩
  let q : Q := Classical.choice (inferInstance : Nonempty Q)
  have hc (m : ℕ) : ∃ i : Fin k, (e (m, q)).val ∈ (c i).region :=
    mem_iUnion.mp (e (m, q)).property
  choose index hi using hc
  apply not_injective_infinite_finite index
  intro m l hml
  let liftCell (i : Fin k) (x : (c i).region) : carrier c :=
    ⟨x.val, mem_iUnion.mpr ⟨i, x.property⟩⟩
  have hp : PreconnectedSpace ((c (index m)).region) :=
    isPreconnected_iff_preconnectedSpace.mp (region_preconnected _)
  let f : (c (index m)).region → ℕ := fun x => (e.symm (liftCell (index m) x)).1
  have hf : Continuous f :=
    continuous_fst.comp (e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))
  have hl : (e (l, q)).val ∈ (c (index m)).region := hml ▸ hi l
  have heq : f ⟨(e (m, q)).val, hi m⟩ = f ⟨(e (l, q)).val, hl⟩ :=
    PreconnectedSpace.constant hp hf
  change (e.symm (e (m, q))).1 = (e.symm (e (l, q))).1 at heq
  simpa using heq

end OMA.Mo281345

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281345.main) := by
  intro h
  have : T2Space OMA.Mo281345.Q := by
    unfold OMA.Mo281345.Q EuclideanQuadrant
    infer_instance
  have : SecondCountableTopology OMA.Mo281345.Q := by
    unfold OMA.Mo281345.Q EuclideanQuadrant
    infer_instance
  obtain ⟨n, k, c, _, he⟩ := h 1 Nat.one_pos (ℕ × OMA.Mo281345.Q)
  exact OMA.Mo281345.no_homeomorph c he
