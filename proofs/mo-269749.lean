import OMAStatements.S_mo_269749

open Set Filter Topology
open scoped unitInterval CompactCoherentification
open OMA.S_mo_269749

namespace Mo269749

private theorem continuous_into_k {D Z : Type} [TopologicalSpace D] [TopologicalSpace Z]
    [CompactlyGeneratedSpace D] {f : D → Z} (hf : Continuous f) :
    Continuous (CompactCoherentification.mk Z ∘ f) := by
  rw [← CompactCoherentification.map_comp_mk]
  exact (CompactCoherentification.continuous_map_of_continuous hf).comp
    CompactCoherentification.continuous_mk

/-- The ordinary product of a compactly generated space with the unit interval is
compactly generated. -/
private theorem compactlyGenerated_cylinder (X : Type) [TopologicalSpace X]
    [CompactlyGeneratedSpace X] : CompactlyGeneratedSpace (X × I) := by
  apply compactlyGeneratedSpace_of_continuous_maps
  intro Y _ f hf
  let F (x : X) : C(I, Y) := ⟨fun t => f (x, t), by
    have H := hf I (fun t : I => (x, t)) (continuous_const.prodMk continuous_id)
    exact H⟩
  have hF : Continuous F := by
    apply continuous_from_compactlyGeneratedSpace
    intro K _ _ _ g hg
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hf (K × I) (Prod.map g id) (hg.prodMap continuous_id)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩

/-- The sequential fan is the union of convergent sequences with their limits identified. -/
private inductive Fan
  | apex
  | point (n m : ℕ)

private def spoke (n : ℕ) : OnePoint ℕ → Fan
  | OnePoint.infty => .apex
  | OnePoint.some m => .point n m

private def glue (x : Σ _ : ℕ, OnePoint ℕ) : Fan := spoke x.1 x.2

private instance : TopologicalSpace Fan := TopologicalSpace.coinduced glue inferInstance

private theorem continuous_spoke (n : ℕ) : Continuous (spoke n) :=
  (continuous_coinduced_rng (f := glue)).comp (continuous_sigmaMk (i := n))

private instance : CompactlyGeneratedSpace Fan :=
  compactlyGeneratedSpace_of_coinduced continuous_coinduced_rng rfl

private theorem isClosed_fan {s : Set Fan} :
    IsClosed s ↔ ∀ n, IsClosed (spoke n ⁻¹' s) := by
  change @IsClosed Fan (TopologicalSpace.coinduced glue inferInstance) s ↔ _
  rw [isClosed_coinduced, isClosed_sigma_iff]
  rfl

private theorem isOpen_fan {s : Set Fan} :
    IsOpen s ↔ ∀ n, IsOpen (spoke n ⁻¹' s) := by
  change @IsOpen Fan (TopologicalSpace.coinduced glue inferInstance) s ↔ _
  rw [isOpen_coinduced, isOpen_sigma_iff]
  rfl

private theorem isOpen_off_apex {s : Set Fan} (hs : Fan.apex ∉ s) : IsOpen s :=
  isOpen_fan.mpr fun _ => (OnePoint.isOpen_iff_of_notMem hs).2 (isOpen_discrete _)

private theorem isClosed_off_apex {s : Set Fan} (hs : Fan.apex ∉ s)
    (hf : ∀ n, {m | Fan.point n m ∈ s}.Finite) : IsClosed s :=
  isClosed_fan.mpr fun n => (OnePoint.isClosed_iff_of_notMem hs).2
    ⟨isClosed_discrete _, (hf n).isCompact⟩

private theorem isClopen_point (n m : ℕ) : IsClopen ({Fan.point n m} : Set Fan) := by
  have ha : Fan.apex ∉ ({Fan.point n m} : Set Fan) := by simp
  refine ⟨isClosed_off_apex ha (fun i => (finite_singleton m).subset ?_), isOpen_off_apex ha⟩
  simp +contextual

private instance : TotallySeparatedSpace Fan := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y hxy
  cases x with
  | apex =>
    cases y with
    | apex => exact (hxy rfl).elim
    | point n m => exact ⟨_, (isClopen_point n m).compl, by simp, by simp⟩
  | point n m => exact ⟨_, isClopen_point n m, rfl, by simpa using hxy.symm⟩

private theorem tendsto_spoke (n : ℕ) : Tendsto (Fan.point n) atTop (𝓝 Fan.apex) := by
  have h : Tendsto (OnePoint.some : ℕ → OnePoint ℕ) atTop (𝓝 OnePoint.infty) := by
    rw [← Nat.cofinite_eq_atTop, ← cocompact_eq_cofinite, ← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  exact ((continuous_spoke n).tendsto OnePoint.infty).comp h

private def activeRows (K : Set Fan) : Set ℕ := {n | ∃ m, Fan.point n m ∈ K}

/-- A compact subset of the fan can meet only finitely many spokes away from the apex. -/
private theorem finite_activeRows {K : Set Fan} (hK : IsCompact K) : (activeRows K).Finite := by
  classical
  choose m hm using (fun n : activeRows K => n.2)
  let selected (n : activeRows K) := Fan.point n (m n)
  have hclosed : IsClosed (range selected) := by
    apply isClosed_off_apex
    · simp [selected]
    · intro n
      apply Set.Subsingleton.finite
      intro i hi j hj
      obtain ⟨a, ha⟩ := hi
      obtain ⟨b, hb⟩ := hj
      have hab : a = b := Subtype.ext ((Fan.point.inj ha).1.trans (Fan.point.inj hb).1.symm)
      subst b
      exact (Fan.point.inj (ha.symm.trans hb)).2
  have hsub : range selected ⊆ K := by
    rintro _ ⟨n, rfl⟩
    exact hm n
  have : CompactSpace (range selected) := isCompact_iff_compactSpace.mp
    (hK.of_isClosed_subset hclosed hsub)
  have : DiscreteTopology (range selected) := discreteTopology_subtype_iff'.2 (by
    rintro _ ⟨n, rfl⟩
    exact ⟨_, (isClopen_point n (m n)).2,
      inter_eq_left.mpr (singleton_subset_iff.mpr (mem_range_self n))⟩)
  have : Finite (range selected) := finite_of_compact_of_discrete
  apply finite_coe_iff.mp
  refine Finite.of_injective (fun n : activeRows K =>
    (⟨selected n, mem_range_self n⟩ : range selected)) ?_
  intro a b hab
  exact Subtype.ext (Fan.point.inj (congrArg Subtype.val hab)).1

private abbrev Base := ℕ → ℝ

private def spike (n m : ℕ) (i : ℕ) : ℝ := if i = n then m else 0

private def witnessPoint (n m : ℕ) : Fan × Base := (.point n m, spike n m)

/-- This set has finite intersection with every compact set but accumulates at the apex
paired with the zero sequence. -/
private def witnessSet : Set (Fan × Base) :=
  range (fun p : ℕ × ℕ => witnessPoint p.1 p.2)

private theorem finite_witnessSet_inter {K : Set (Fan × Base)} (hK : IsCompact K) :
    (witnessSet ∩ K).Finite := by
  have hrows := finite_activeRows (hK.image continuous_fst)
  let hits (n : ℕ) : Set ℕ := {m | witnessPoint n m ∈ K}
  have hh (n : ℕ) : (hits n).Finite := by
    let coord (q : Fan × Base) := q.2 n
    obtain ⟨r, hr⟩ := (hK.image ((continuous_apply n).comp continuous_snd :
      Continuous coord)).bddAbove
    obtain ⟨N, hN⟩ := exists_nat_gt r
    refine (finite_lt_nat N).subset fun m hm => ?_
    have hmr : (m : ℝ) ≤ r := by
      simpa [coord, witnessPoint, spike] using
        hr (mem_image_of_mem coord (show witnessPoint n m ∈ K from hm))
    exact_mod_cast hmr.trans_lt hN
  refine (hrows.biUnion fun n _ => (hh n).image (witnessPoint n)).subset ?_
  rintro _ ⟨⟨⟨n, m⟩, rfl⟩, hmem⟩
  exact mem_biUnion (show n ∈ activeRows (Prod.fst '' K) from
    ⟨m, mem_image_of_mem Prod.fst hmem⟩) (mem_image_of_mem (witnessPoint n) hmem)

private theorem not_isClosed_witnessSet : ¬ IsClosed witnessSet := by
  classical
  intro hclosed
  have ha : (Fan.apex, (0 : Base)) ∈ witnessSetᶜ := by
    simp [witnessSet, witnessPoint]
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hclosed.isOpen_compl.mem_nhds ha)
  have hs (n : ℕ) : ∃ m, Fan.point n m ∈ U := ((tendsto_spoke n).eventually hU).exists
  choose m hm using hs
  have hv : Tendsto (fun n => spike n (m n)) atTop (𝓝 (0 : Base)) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [spike, hn.ne]
  obtain ⟨n, hn⟩ := (hv.eventually hV).exists
  exact (hUV (show witnessPoint n (m n) ∈ U ×ˢ V from ⟨hm n, hn⟩))
    (mem_range_self (n, m n))

private theorem not_continuous_kProduct :
    ¬ Continuous (CompactCoherentification.mk (Fan × Base)) := by
  intro hc
  have hclosed : IsClosed (CompactCoherentification.mk (Fan × Base) '' witnessSet) := by
    rw [CompactCoherentification.isClosed_iff, Equiv.preimage_image]
    intro K hK
    rw [← Subtype.preimage_coe_inter_self]
    exact (finite_witnessSet_inter hK).isClosed.preimage_val
  exact not_isClosed_witnessSet (by simpa only [Equiv.preimage_image] using hclosed.preimage hc)

private abbrev Total := 𝐤(Fan × Base)

private noncomputable def forget : Total → Fan × Base :=
  (CompactCoherentification.mk (Fan × Base)).symm

private theorem continuous_forget : Continuous forget :=
  CompactCoherentification.continuous_mk_symm

private noncomputable def project (e : Total) : Base := (forget e).2

/-- In the compactly generated category the product projection lifts homotopies by retaining
the fan coordinate. -/
private theorem project_cg : IsHurewiczFibrationCG project := by
  refine ⟨inferInstance, inferInstance, continuous_snd.comp continuous_forget, ?_⟩
  intro X _ hX f H hf hH h0
  have : CompactlyGeneratedSpace (X × I) := compactlyGenerated_cylinder X
  refine ⟨fun q => CompactCoherentification.mk (Fan × Base) ((forget (f q.1)).1, H q),
    ?_, ?_, ?_⟩
  · exact continuous_into_k (((continuous_fst.comp continuous_forget).comp
      (hf.comp continuous_fst)).prodMk hH)
  · intro x
    change CompactCoherentification.mk (Fan × Base) ((forget (f x)).1, H (x, 0)) = f x
    rw [h0]
    rfl
  · intro x t
    rfl

/-- At time one, a lift over the ordinary product would give a continuous identity map
from the ordinary product to its compactly generated refinement. -/
private theorem project_not_top : ¬ IsHurewiczFibrationTop project := by
  intro h
  let f : Fan × Base → Total := fun x => CompactCoherentification.mk (Fan × Base) (x.1, 0)
  have hf : Continuous f := by
    have hfan : Continuous (fun a : Fan => CompactCoherentification.mk (Fan × Base) (a, 0)) :=
      continuous_into_k (continuous_id.prodMk continuous_const)
    exact hfan.comp continuous_fst
  let H : (Fan × Base) × I → Base := fun q n => (q.2 : ℝ) * q.1.2 n
  have hH : Continuous H := continuous_pi fun n =>
    (continuous_subtype_val.comp continuous_snd).mul
      ((continuous_apply n).comp (continuous_snd.comp continuous_fst))
  have h0 (x : Fan × Base) : H (x, 0) = project (f x) := by
    ext n
    simp [H, f, project, forget]
  obtain ⟨lift, hlift, hstart, hlies⟩ := h.2 (Fan × Base) f H hf hH h0
  have hfinal (x : Fan × Base) : lift (x, 1) = CompactCoherentification.mk (Fan × Base) x := by
    apply (CompactCoherentification.mk (Fan × Base)).symm.injective
    refine Prod.ext ?_ ?_
    · let g (t : I) := (forget (lift (x, t))).1
      have hg : Continuous g := (continuous_fst.comp continuous_forget).comp
        (hlift.comp (continuous_const.prodMk continuous_id))
      calc
        g 1 = g 0 := TotallyDisconnectedSpace.eq_of_continuous g hg 1 0
        _ = x.1 := by simp [g, hstart, f, forget]
    · change project (lift (x, 1)) = x.2
      rw [hlies]
      ext n
      simp [H]
  apply not_continuous_kProduct
  have hlast : Continuous (fun x : Fan × Base => lift (x, (1 : I))) :=
    hlift.comp (continuous_id.prodMk continuous_const)
  simpa only [hfinal] using hlast

end Mo269749

open Mo269749 in
theorem OMA.solution : type_of% @OMA.S_mo_269749.main := by
  exact ⟨Total, Base, inferInstance, inferInstance, project, inferInstance, inferInstance,
    project_cg, project_not_top⟩
