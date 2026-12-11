import OMAStatements.S_mo_132327

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff Manifold

namespace OMA.SurfaceDensity

open OMA.S_mo_132327

variable {d : ℕ} {S : Set (E (d + 1))}

section Geometry

variable [NeZero d] [ChartedSpace (EuclideanHalfSpace d) S]
  {l : ℕ∞ω} [IsManifold (𝓡∂ d) l S]

private theorem chart_neighborhood (hl : 1 ≤ l)
    (hemb : ContMDiff (𝓡∂ d) 𝓘(ℝ, E (d + 1)) l (Subtype.val : S → E (d + 1)))
    (x : S) :
    ∃ V ∈ 𝓝 x, (μH[d] : Measure S) V < ⊤ ∧
      (μH[d] : Measure S) (V ∩ (𝓡∂ d).boundary S) = 0 := by
  let I := 𝓡∂ d
  let e := extChartAt I x
  let m : Measure (E d) := μH[d]
  let _ : m.IsAddHaarMeasure := by
    simpa [m, finrank_euclideanSpace] using
      (isAddHaarMeasure_hausdorffMeasure (E := E d))
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hn : l ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hl)
  let c : E d →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hc : m (frontier (range I)) = 0 := by
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    have hker : {y : E d | 0 = y.ofLp 0} = (LinearMap.ker c.toLinearMap : Set (E d)) := by
      ext y
      change (0 = y.ofLp 0) ↔ c y = 0
      exact eq_comm
    rw [hker]
    apply m.addHaar_submodule
    intro ht
    have hh : EuclideanSpace.single (0 : Fin d) (1 : ℝ) ∈ LinearMap.ker c.toLinearMap := by
      rw [ht]
      trivial
    change c (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) = 0 at hh
    simp [c] at hh
  have hs : ContDiffWithinAt ℝ 1 ((Subtype.val : S → E (d + 1)) ∘ e.symm)
      (range I) (e x) := by
    have hh := (contMDiffAt_iff.mp (hemb x)).2.of_le hl
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at hh
    exact hh
  obtain ⟨K, T, hT, hLip⟩ := hs.exists_lipschitzOnWith I.convex_range
  let A := T ∩ (e.target ∩ Metric.closedBall (e x) 1)
  have hA : A ∈ 𝓝[range I] e x := by
    exact inter_mem hT (inter_mem (extChartAt_target_mem_nhdsWithin x)
      (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ zero_lt_one)))
  let V := e.source ∩ e ⁻¹' A
  have hV : V ∈ 𝓝 x := by
    have hcon := (continuousOn_extChartAt (I := I) x) x (mem_extChartAt_source x)
    have hns : 𝓝[e.source] x = 𝓝 x := nhdsWithin_eq_nhds.mpr (extChartAt_source_mem_nhds x)
    change Tendsto e (𝓝[e.source] x) (𝓝 (e x)) at hcon
    rw [hns] at hcon
    have htend : Tendsto e (𝓝 x) (𝓝[range I] e x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hcon, ?_⟩
      filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
      exact extChartAt_target_subset_range x (e.map_source hy)
    exact inter_mem (extChartAt_source_mem_nhds x) (htend hA)
  have hLipS : LipschitzOnWith K e.symm A := by
    intro a ha b hb
    exact hLip (show a ∈ T from ha.1) (show b ∈ T from hb.1)
  have hfin : m A < ⊤ :=
    (measure_mono (fun _ ha => ha.2.2)).trans_lt (isCompact_closedBall _ _).measure_lt_top
  refine ⟨V, hV, ?_, ?_⟩
  · have hin : V ⊆ e.symm '' A := fun y hy =>
      ⟨e y, hy.2, e.left_inv hy.1⟩
    exact ((measure_mono hin).trans (hLipS.hausdorffMeasure_image_le hd)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top) hfin)
  · have hin : V ∩ I.boundary S ⊆ e.symm '' (A ∩ frontier (range I)) := by
      intro y hy
      refine ⟨e y, ⟨hy.1.2, ?_⟩, e.left_inv hy.1.1⟩
      have hyb : I.IsBoundaryPoint y := hy.2
      have hnint : ¬ I.IsInteriorPoint y := (I.isBoundaryPoint_iff.mp hyb).2
      have hys : y ∈ (chartAt (EuclideanHalfSpace d) x).source := by
        rw [← extChartAt_source (I := I)]
        exact hy.1.1
      have hc' := (I.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas _ x) hys).not.mp hnint
      refine ⟨subset_closure (extChartAt_target_subset_range x (e.map_source hy.1.1)), ?_⟩
      intro hi
      apply hc'
      exact (chartAt (EuclideanHalfSpace d) x).mem_interior_extend_target
        ((chartAt (EuclideanHalfSpace d) x).map_source hys) hi
    apply measure_mono_null hin
    apply le_antisymm ((hLipS.mono inter_subset_left).hausdorffMeasure_image_le hd |>.trans ?_) bot_le
    change (↑K : ℝ≥0∞) ^ (d : ℝ) * m (A ∩ frontier (range I)) ≤ 0
    rw [show m (A ∩ frontier (range I)) = 0 from measure_mono_null inter_subset_right hc, mul_zero]

private theorem boundary_null (hl : 1 ≤ l)
    (hemb : ContMDiff (𝓡∂ d) 𝓘(ℝ, E (d + 1)) l (Subtype.val : S → E (d + 1))) :
    (μH[d] : Measure S) ((𝓡∂ d).boundary S) = 0 := by
  classical
  by_cases hS : Nonempty S
  · let _ := hS
    choose V hV _ hnull using chart_neighborhood hl hemb
    choose W hWV hWo hxW using fun x => mem_nhds_iff.mp (hV x)
    have hcov : (univ : Set S) ⊆ ⋃ x, W x :=
      fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩
    obtain ⟨a, ha⟩ := isLindelof_univ.indexed_countable_subcover W hWo hcov
    have hsub : (𝓡∂ d).boundary S ⊆ ⋃ n, (V (a n) ∩ (𝓡∂ d).boundary S) := by
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (ha (mem_univ x))
      exact mem_iUnion.mpr ⟨n, hWV _ hn, hx⟩
    exact measure_mono_null hsub (measure_iUnion_null fun n => hnull (a n))
  · have hb : (𝓡∂ d).boundary S = ∅ := by
      ext x
      exact False.elim (hS ⟨x⟩)
    rw [hb, measure_empty]

end Geometry

private theorem test_continuous {U : Set S} {g : S → ℝ} (hg : C1Test U g) :
    Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨F, hF, heq⟩ := hg.2.2 x
  exact (continuousAt_congr heq).mp (hF.continuous.comp continuous_subtype_val).continuousAt

private theorem test_add {U : Set S} {f g : S → ℝ} (hf : C1Test U f) (hg : C1Test U g) :
    C1Test U (f + g) := by
  refine ⟨hf.1.add hg.1, ?_, ?_⟩
  · exact (tsupport_add f g).trans (union_subset hf.2.1 hg.2.1)
  · intro x
    obtain ⟨F, hF, heF⟩ := hf.2.2 x
    obtain ⟨G, hG, heG⟩ := hg.2.2 x
    exact ⟨F + G, hF.add hG, heF.add heG⟩

private theorem test_h1 {U : Set S} {μ : Measure S} [IsLocallyFiniteMeasure μ]
    {g : S → ℝ} (hg : C1Test U g) : H1 μ g := by
  classical
  have hmem : MemLp g 2 μ := (test_continuous hg).memLp_of_hasCompactSupport hg.1
  have hlocal (x : S) : ∃ K : ℝ≥0, ∃ V : Set S, IsOpen V ∧ x ∈ V ∧ LipschitzOnWith K g V := by
    obtain ⟨F, hF, heq⟩ := hg.2.2 x
    obtain ⟨K, A, hA, hLip⟩ := hF.contDiffAt.exists_lipschitzOnWith (x := x.val)
    have ht : Subtype.val ⁻¹' A ∩ {y | (F ∘ Subtype.val) y = g y} ∈ 𝓝 x :=
      inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds hA) heq
    obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp ht
    refine ⟨K, V, hVo, hxV, ?_⟩
    intro a ha b hb
    rw [← (hV ha).2, ← (hV hb).2]
    exact hLip (hV ha).1 (hV hb).1
  choose K V hVo hxV hLip using hlocal
  obtain ⟨t, ht⟩ := hg.1.elim_finite_subcover V hVo (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  let C := t.sup K
  let b := (tsupport g).indicator (fun _ => C)
  have hbound : LocalBound g b := by
    intro x
    by_cases hx : x ∈ tsupport g
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
      refine ⟨V y, (hVo y).mem_nhds hxy, ?_⟩
      rw [show b x = C from indicator_of_mem hx _]
      exact (hLip y).weaken (Finset.le_sup hy)
    · refine ⟨(tsupport g)ᶜ, (isClosed_tsupport g).isOpen_compl.mem_nhds hx, ?_⟩
      intro a ha b hb
      change edist (g a) (g b) ≤ _
      rw [image_eq_zero_of_notMem_tsupport ha, image_eq_zero_of_notMem_tsupport hb, edist_self]
      exact bot_le
  have hb : MemLp (fun x => (b x : ℝ)) 2 μ := by
    have he : (fun x => (b x : ℝ)) = (tsupport g).indicator (fun _ => (C : ℝ)) := by
      funext x
      by_cases hx : x ∈ tsupport g <;> simp [b, hx]
    rw [he]
    exact memLp_indicator_const _ (isClosed_tsupport g).measurableSet _ (Or.inr hg.1.measure_lt_top.ne)
  refine ⟨hmem, _, hb.eLpNorm_lt_top, fun ε hε => ⟨g, b, hmem, hbound, hb, le_rfl, ?_⟩⟩
  simpa using hε

private theorem smooth_cutoff [LocallyCompactSpace S]
    {K W : Set S} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) (c : ℝ) :
    ∃ g : S → ℝ, C1Test W g ∧ EqOn g (fun _ => c) K ∧
      EqOn g 0 Wᶜ ∧ ∀ x, ∃ t ∈ Icc (0 : ℝ) 1, g x = c * t := by
  obtain ⟨V, hVo, hKV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure hK hW hKW
  obtain ⟨A, hAo, hA⟩ := isOpen_induced_iff.mp hVo
  let L : Set (E (d + 1)) := Subtype.val '' K
  have hL : IsClosed L := (hK.image continuous_subtype_val).isClosed
  have hLA : L ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Subtype.val ⁻¹' A
    rw [hA]
    exact hKV hx
  obtain ⟨u, hzero, hone, _⟩ := exists_continuous_zero_one_of_isClosed
    hAo.isClosed_compl hL (disjoint_compl_left_iff_subset.mpr hLA)
  obtain ⟨q, hq, hqu, hsup⟩ := u.continuous.exists_contDiff_approx 1
    (ε := fun _ => 1 / 4) continuous_const (fun _ => by norm_num)
  let v (z : E (d + 1)) := Real.smoothTransition (2 * q z)
  have hv : ContDiff ℝ 1 v :=
    (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.mul hq)
  have hv0 : EqOn v 0 Aᶜ := by
    intro z hz
    have hqz : q z = 0 := by
      by_contra h
      exact hsup h (hzero hz)
    change Real.smoothTransition (2 * q z) = 0
    rw [hqz, mul_zero]
    exact Real.smoothTransition.zero_of_nonpos le_rfl
  have hv1 : EqOn v 1 L := by
    intro z hz
    have hu : u z = 1 := hone hz
    have hh := hqu z
    rw [hu, Real.dist_eq, abs_lt] at hh
    exact Real.smoothTransition.one_of_one_le (by linarith [hh.1])
  let G (z : E (d + 1)) := c * v z
  let g : S → ℝ := G ∘ Subtype.val
  have hgv : Function.support g ⊆ V := by
    intro x hx
    by_contra hxV
    have hxA : x.val ∈ Aᶜ := by
      intro hxA
      apply hxV
      rw [← hA]
      exact hxA
    apply hx
    change c * v x.val = 0
    rw [show v x.val = 0 from hv0 hxA, mul_zero]
  have hgt : tsupport g ⊆ closure V := closure_mono hgv
  refine ⟨g, ⟨hVc.of_isClosed_subset (isClosed_tsupport g) hgt, hgt.trans hVW,
    fun _ => ⟨G, contDiff_const.mul hv, EventuallyEq.rfl⟩⟩, ?_, ?_, ?_⟩
  · intro x hx
    change c * v x.val = c
    rw [show v x.val = 1 from hv1 ⟨x, hx, rfl⟩, mul_one]
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => hx (hVW (hgt h)))
  · intro x
    exact ⟨v x.val, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩

private theorem approximate_indicator [LocallyCompactSpace S] {μ : Measure S} [μ.Regular]
    {U : Set S} (hU : IsOpen U) (hUμ : μ Uᶜ = 0)
    (c : ℝ) {s : Set S} (hs : MeasurableSet s) (hμs : μ s < ⊤)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : S → ℝ, eLpNorm (g - s.indicator (fun _ => c)) 2 μ ≤ ε ∧ C1Test U g := by
  have hcon : Continuous (fun t : ℝ≥0∞ => ‖c‖ₑ * (t + t) ^ (1 / (2 : ℝ))) :=
    (ENNReal.continuous_const_mul (by simp)).comp
      (ENNReal.continuous_rpow_const.comp (continuous_id.add continuous_id))
  have hz : ‖c‖ₑ * ((0 : ℝ≥0∞) + 0) ^ (1 / (2 : ℝ)) = 0 := by
    rw [add_zero, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
  have hev : ∀ᶠ t : ℝ≥0∞ in 𝓝 0, ‖c‖ₑ * (t + t) ^ (1 / (2 : ℝ)) < ε := by
    have ht := hcon.continuousAt (x := 0)
    apply ht
    change Iio ε ∈ 𝓝 (‖c‖ₑ * ((0 : ℝ≥0∞) + 0) ^ (1 / (2 : ℝ)))
    rw [hz]
    exact Iio_mem_nhds (pos_iff_ne_zero.mpr hε)
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.mp hev
  have hsmall : ‖c‖ₑ * (δ + δ) ^ (1 / (2 : ℝ)) < ε := hδε (mem_Iic.mpr le_rfl)
  have hμint : μ (s ∩ U) = μ s := measure_inter_conull hUμ
  obtain ⟨K, hK, hKc, hKμ⟩ := (hs.inter hU.measurableSet).exists_isCompact_lt_add
    (by rw [hμint]; exact hμs.ne) hδ.ne'
  rw [hμint] at hKμ
  obtain ⟨W, hWs, hWo, hWμ⟩ := s.exists_isOpen_lt_add hμs.ne hδ.ne'
  have hKW : K ⊆ W := fun x hx => hWs (hK hx).1
  obtain ⟨g, hg, hg1, hg0, hgI⟩ := smooth_cutoff hKc (hWo.inter hU)
    (fun x hx => ⟨hKW hx, (hK hx).2⟩) c
  have hKfin : μ K ≠ ⊤ :=
    ((measure_mono (hK.trans inter_subset_left)).trans_lt hμs).ne
  have hdiff : μ (W \ K) ≤ δ + δ :=
    (measure_sdiff_le_iff_le_add hKc.isClosed.measurableSet.nullMeasurableSet hKW hKfin).mpr
      (by
        calc
          μ W ≤ μ s + δ := hWμ.le
          _ ≤ (μ K + δ) + δ := add_le_add hKμ.le le_rfl
          _ = μ K + (δ + δ) := add_assoc _ _ _)
  have hnorm : eLpNorm (g - s.indicator (fun _ => c)) 2 μ ≤
      eLpNorm ((W \ K).indicator (fun _ => c)) 2 μ := by
    apply eLpNorm_mono
    intro x
    by_cases hxs : x ∈ s
    · by_cases hxK : x ∈ K
      · have hx : x ∉ W \ K := fun hh => hh.2 hxK
        simp [Pi.sub_apply, hxs, hx, show g x = c from hg1 hxK]
      · have hx : x ∈ W \ K := ⟨hWs hxs, hxK⟩
        obtain ⟨t, ht, he⟩ := hgI x
        simp only [Pi.sub_apply, indicator_of_mem hxs, indicator_of_mem hx, he]
        rw [← mul_sub_one, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · by_cases hxW : x ∈ W
      · have hx : x ∈ W \ K := ⟨hxW, fun hk => hxs (hK hk).1⟩
        obtain ⟨t, ht, he⟩ := hgI x
        simp only [Pi.sub_apply, indicator_of_notMem hxs, indicator_of_mem hx, sub_zero, he]
        rw [norm_mul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_right (norm_nonneg _) ht.2
      · have hgz : g x = 0 := hg0 (fun hx => hxW hx.1)
        simp [Pi.sub_apply, hxs, hgz]
  refine ⟨g, hnorm.trans ?_, hg.1, hg.2.1.trans inter_subset_right, hg.2.2⟩
  rw [eLpNorm_indicator_const (hWo.measurableSet.diff hKc.isClosed.measurableSet)
    (by norm_num) ENNReal.ofNat_ne_top]
  have htt : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htt]
  calc
    ‖c‖ₑ * μ (W \ K) ^ (1 / (2 : ℝ)) ≤ ‖c‖ₑ * (δ + δ) ^ (1 / (2 : ℝ)) := by gcongr
    _ ≤ ε := hsmall.le

end OMA.SurfaceDensity

open OMA.S_mo_132327 OMA.SurfaceDensity

theorem OMA.solution : type_of% @OMA.S_mo_132327.main := by
  intro d hd S hchart l hman hl hemb _himm
  dsimp only
  let μ : Measure S := μH[d]
  let U := (𝓡∂ d).interior S
  let _ : LocallyCompactSpace (EuclideanHalfSpace d) := (𝓡∂ d).locallyCompactSpace
  let _ : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace d) S
  let _ : IsLocallyFiniteMeasure μ := ⟨fun x => by
    obtain ⟨V, hV, hfin, _⟩ := chart_neighborhood hl hemb x
    exact ⟨V, hV, hfin⟩⟩
  have hb : μ ((𝓡∂ d).boundary S) = 0 := boundary_null hl hemb
  have hU : IsOpen U := (𝓡∂ d).isOpen_interior (ne_of_gt (lt_of_lt_of_le zero_lt_one hl))
  have hUμ : μ Uᶜ = 0 := by
    rw [show Uᶜ = (𝓡∂ d).boundary S from (𝓡∂ d).compl_interior, hb]
  refine ⟨hb, fun g hg => test_h1 hg, ?_⟩
  intro f hf ε hε
  obtain ⟨η, hη, hηε⟩ := exists_between hε
  obtain ⟨g, hfg, hg⟩ := MemLp.induction_dense (μ := μ) (p := 2)
    ENNReal.ofNat_ne_top (C1Test U) (fun c _ hs hμs _ hδ =>
      approximate_indicator hU hUμ c hs hμs hδ)
    (fun _ _ => test_add) (fun _ hg => (test_continuous hg).aestronglyMeasurable) hf hη.ne'
  exact ⟨g, hg, test_h1 hg, hfg.trans_lt hηε⟩
