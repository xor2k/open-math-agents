import OMAStatements.S_mo_467162
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Zorn
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Set Metric MeasureTheory Topology TopologicalSpace
open scoped ENNReal unitInterval

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma closed_component_in {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsClosed S) (z : X) : IsClosed (connectedComponentIn S z) := by
  by_cases hz : z ∈ S
  · rw [connectedComponentIn_eq_image hz]
    exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hz]
    exact isClosed_empty

-- Each component of a proper compact portion cut out by a closed ball reaches its sphere.
private lemma component_reaches {K : Set Plane} (hc : IsCompact K) (hk : IsConnected K)
    {a z : Plane} {r : ℝ} (hz : z ∈ K ∩ closedBall a r)
    (hout : ¬ K ⊆ closedBall a r) :
    (connectedComponentIn (K ∩ closedBall a r) z ∩ sphere a r).Nonempty := by
  classical
  let S := K ∩ closedBall a r
  let E : Set S := Subtype.val ⁻¹' sphere a r
  let : CompactSpace S := isCompact_iff_compactSpace.mp (hc.inter_right isClosed_closedBall)
  let u : S := ⟨z, hz⟩
  by_contra h
  have hd : Disjoint E (⋂ U : {U : Set S // IsClopen U ∧ u ∈ U}, (U : Set S)) := by
    rw [← connectedComponent_eq_iInter_isClopen, Set.disjoint_left]
    intro v hv hvc
    apply h
    refine ⟨v.val, ?_, hv⟩
    rw [connectedComponentIn_eq_image hz]
    exact ⟨v, hvc, rfl⟩
  obtain ⟨T, hT⟩ := (show IsClosed E from isClosed_sphere.preimage continuous_subtype_val).isCompact.elim_finite_subfamily_closed
    (fun U : {U : Set S // IsClopen U ∧ u ∈ U} => (U : Set S))
    (fun U => U.property.1.1) (disjoint_iff_inter_eq_empty.mp hd)
  let V : Set S := ⋂ U ∈ T, (U : Set S)
  have hV : IsClopen V := isClopen_biInter_finset fun U _ => U.property.1
  have hu : u ∈ V := mem_iInter₂.mpr fun U _ => U.property.2
  have hVB : ∀ v ∈ V, v.val ∈ ball a r := by
    intro v hv
    have hrs : dist v.val a ≤ r := v.property.2
    exact lt_of_le_of_ne hrs (fun he => (Set.disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hT)) (show v ∈ E from he) hv)
  let W : Set K := (fun v : S => (⟨v.val, v.property.1⟩ : K)) '' V
  have hWclosed : IsClosed W := by
    exact (hV.1.isCompact.image (continuous_subtype_val.subtype_mk _)).isClosed
  have hWopen : IsOpen W := by
    obtain ⟨O, hO, hVO⟩ := isOpen_induced_iff.mp hV.2
    have heq : W = Subtype.val ⁻¹' (O ∩ ball a r) := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨by change v ∈ Subtype.val ⁻¹' O; rwa [hVO], hVB v hv⟩
      · rintro ⟨hwO, hwB⟩
        let v : S := ⟨w.val, w.property, ball_subset_closedBall hwB⟩
        exact ⟨v, by rw [← hVO]; exact hwO, Subtype.ext rfl⟩
    rw [heq]
    exact (hO.inter isOpen_ball).preimage continuous_subtype_val
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hk
  have hfull : W = univ := (show IsClopen W from ⟨hWclosed, hWopen⟩).eq_univ
    ⟨⟨z, hz.1⟩, u, hu, rfl⟩
  apply hout
  intro w hw
  have hwW : (⟨w, hw⟩ : K) ∈ W := by simp [hfull]
  obtain ⟨v, hv, hvw⟩ := hwW
  have he : v.val = w := congrArg Subtype.val hvw
  exact ball_subset_closedBall (he ▸ hVB v hv)

private lemma rank_plane : 1 < Module.rank ℝ Plane := by
  rw [← Module.finrank_eq_rank]
  simp [Plane, finrank_euclideanSpace]

private lemma meets_frontier_of_two_components {K : Set Plane} (hK : IsClosed K)
    {a z w : Plane} {r t : ℝ}
    (hne : connectedComponentIn (K ∩ closedBall a r) z ≠
      connectedComponentIn (K ∩ closedBall a r) w)
    (ht : t < r)
    (hz : (connectedComponentIn (K ∩ closedBall a r) z ∩ sphere a t).Nonempty)
    (hw : (connectedComponentIn (K ∩ closedBall a r) w ∩ sphere a t).Nonempty) :
    (connectedComponentIn (K ∩ closedBall a r) z ∩ sphere a t ∩ frontier K).Nonempty := by
  let S := K ∩ closedBall a r
  let C := connectedComponentIn S z
  let D := connectedComponentIn S w
  let T := sphere a t
  by_contra hn
  have hc : IsClosed C := closed_component_in (hK.inter isClosed_closedBall) z
  have hopen : IsOpen (Subtype.val ⁻¹' C : Set T) := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    have hvK : v.val ∈ K := (connectedComponentIn_subset S z hv).1
    have hvInt : v.val ∈ interior K := by
      by_contra hi
      apply hn
      exact ⟨v.val, ⟨hv, v.property⟩, ⟨subset_closure hvK, hi⟩⟩
    have hvB : v.val ∈ ball a r := (mem_sphere.mp v.property).trans_lt ht
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_interior.inter isOpen_ball).mem_nhds ⟨hvInt, hvB⟩)
    have hball : ball v.val ε ⊆ C := by
      rw [show C = connectedComponentIn S v.val from connectedComponentIn_eq hv]
      refine (convex_ball _ _).isPreconnected.subset_connectedComponentIn (mem_ball_self hε) ?_
      exact hsub.trans (inter_subset_inter interior_subset ball_subset_closedBall)
    exact Filter.mem_of_superset ((isOpen_ball.preimage continuous_subtype_val).mem_nhds
      (show v.val ∈ ball v.val ε from mem_ball_self hε)) (fun _ hv' => hball hv')
  obtain ⟨p, hp, hpT⟩ := hz
  have ht0 : 0 ≤ t := (dist_nonneg (x := p) (y := a)).trans_eq (mem_sphere.mp hpT)
  let : ConnectedSpace T := isConnected_iff_connectedSpace.mp (isConnected_sphere rank_plane a ht0)
  have he : (Subtype.val ⁻¹' C : Set T) = univ :=
    (show IsClopen (Subtype.val ⁻¹' C : Set T) from
      ⟨hc.preimage continuous_subtype_val, hopen⟩).eq_univ ⟨⟨p, hpT⟩, hp⟩
  obtain ⟨q, hqD, hqT⟩ := hw
  have hqC : q ∈ C := show (⟨q, hqT⟩ : T) ∈ Subtype.val ⁻¹' C by rw [he]; trivial
  exact hne ((connectedComponentIn_eq hqC).trans (connectedComponentIn_eq hqD).symm)

-- If several components cross the annulus, each contributes at least half the radius
-- in boundary length.
private lemma finite_nearby_components {K : Set Plane} (hc : IsCompact K) (hk : IsConnected K)
    (hμ : Measure.hausdorffMeasure 1 (frontier K) < ⊤)
    (a : Plane) {r : ℝ} (hr : 0 < r) :
    (connectedComponentIn (K ∩ closedBall a r) '' (K ∩ ball a (r / 2))).Finite := by
  classical
  let S := K ∩ closedBall a r
  let V := K ∩ ball a (r / 2)
  let μ : Measure Plane := Measure.hausdorffMeasure 1
  have hVS : V ⊆ S := inter_subset_inter_right _ (fun x hx =>
    (show dist x a < r / 2 from hx).le.trans (by linarith))
  by_cases hout : K ⊆ closedBall a r
  · have hS : S = K := inter_eq_left.mpr hout
    refine (finite_singleton K).subset ?_
    rintro C ⟨z, hz, rfl⟩
    rw [show connectedComponentIn S z = K from ?_]
    · exact mem_singleton _
    rw [hS]
    exact (connectedComponentIn_subset K z).antisymm
      (hk.isPreconnected.subset_connectedComponentIn hz.1 Subset.rfl)
  let F := connectedComponentIn S '' V
  change F.Finite
  by_contra hf
  let : Infinite F := Set.infinite_coe_iff.mpr hf
  let e := Infinite.natEmbedding F
  choose z hz he using fun n : ℕ => (e n).property
  have hne (n m : ℕ) (hnm : n ≠ m) :
      connectedComponentIn S (z n) ≠ connectedComponentIn S (z m) := by
    intro h
    exact hnm (e.injective (Subtype.ext ((he n).symm.trans (h.trans (he m)))))
  have hhit (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (r / 2) r) :
      (connectedComponentIn S (z n) ∩ sphere a t).Nonempty := by
    obtain ⟨w, hw, hwr⟩ := component_reaches hc hk (hVS (hz n)) hout
    obtain ⟨v, hv, hvt⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn (hVS (hz n))) hw
      (f := fun x => dist x a) (continuous_id.dist continuous_const).continuousOn
      (show t ∈ Icc (dist (z n) a) (dist w a) from
        ⟨(show dist (z n) a < r / 2 from (hz n).2).le.trans ht.1.le,
          ht.2.le.trans_eq (mem_sphere.mp hwr).symm⟩)
    exact ⟨v, hv, hvt⟩
  let B (n : ℕ) := connectedComponentIn S (z n) ∩ frontier K
  have hB (n : ℕ) : μ (B n) ≥ ENNReal.ofReal (r - r / 2) := by
    have himage : Ioo (r / 2) r ⊆ (fun u : Plane => dist u a) '' B n := by
      intro t ht
      obtain ⟨u, ⟨hu, hut⟩, huf⟩ := meets_frontier_of_two_components hc.isClosed
        (hne n (n + 1) (by omega)) ht.2 (hhit n ht) (hhit (n + 1) ht)
      exact ⟨u, ⟨hu, huf⟩, hut⟩
    have hLip : LipschitzWith 1 (fun u : Plane => dist u a) := LipschitzWith.dist_left a
    have hmeasure := hLip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (B n)
    rw [hausdorffMeasure_real] at hmeasure
    have hvol := measure_mono (μ := volume) himage
    rw [Real.volume_Ioo] at hvol
    exact hvol.trans (by simpa [μ] using hmeasure)
  have hdis : Pairwise (Function.onFun Disjoint B) := by
    intro n m hnm
    change Disjoint (B n) (B m)
    rw [Set.disjoint_left]
    intro u hu hv
    exact hne n m hnm ((connectedComponentIn_eq hu.1).trans
      (connectedComponentIn_eq hv.1).symm)
  have hmeas (n : ℕ) : MeasurableSet (B n) :=
    ((closed_component_in (hc.isClosed.inter isClosed_closedBall) _).inter
      isClosed_frontier).measurableSet
  have hsum : (∑' n : ℕ, μ (B n)) ≤ μ (frontier K) := by
    rw [← measure_iUnion hdis hmeas]
    exact measure_mono (iUnion_subset fun _ => inter_subset_right)
  have hpos : ENNReal.ofReal (r - r / 2) ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  apply hμ.not_ge
  calc
    ⊤ = ∑' _ : ℕ, ENNReal.ofReal (r - r / 2) := (ENNReal.tsum_const_eq_top_of_ne_zero hpos).symm
    _ ≤ ∑' n : ℕ, μ (B n) := ENNReal.tsum_le_tsum hB
    _ ≤ μ (frontier K) := hsum

private lemma locally_connected_of_frontier {K : Set Plane} (hc : IsCompact K)
    (hk : IsConnected K) (hμ : Measure.hausdorffMeasure 1 (frontier K) < ⊤) :
    LocallyConnectedSpace K := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro a U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let S := K ∩ closedBall a.val (r / 2)
  let V := K ∩ ball a.val ((r / 2) / 2)
  let C := connectedComponentIn S a.val
  have haS : a.val ∈ S := ⟨a.property, mem_closedBall_self (by positivity)⟩
  have haC : a.val ∈ C := mem_connectedComponentIn haS
  have hfin : (connectedComponentIn S '' V).Finite :=
    finite_nearby_components hc hk hμ a.val (by positivity)
  let F := (connectedComponentIn S '' V) \ {C}
  have hF : F.Finite := hfin.subset sdiff_subset
  have hclosed : IsClosed (⋃ B ∈ F, B) := by
    apply hF.isClosed_biUnion
    rintro B ⟨⟨z, _, rfl⟩, _⟩
    exact closed_component_in (hc.isClosed.inter isClosed_closedBall) z
  have hanot : a.val ∉ ⋃ B ∈ F, B := by
    intro ha
    obtain ⟨B, ⟨⟨z, _, rfl⟩, hn⟩, hz⟩ := mem_iUnion₂.mp ha
    exact hn (mem_singleton_iff.mpr (connectedComponentIn_eq hz))
  have hopen : IsOpen (Subtype.val ⁻¹'
      (ball a.val ((r / 2) / 2) \ ⋃ B ∈ F, B) : Set K) :=
    (isOpen_ball.sdiff hclosed).preimage continuous_subtype_val
  have hsub : (Subtype.val ⁻¹' (ball a.val ((r / 2) / 2) \ ⋃ B ∈ F, B) : Set K)
      ⊆ Subtype.val ⁻¹' C := by
    rintro z ⟨hzball, hznot⟩
    have hzV : z.val ∈ V := ⟨z.property, hzball⟩
    have hzS : z.val ∈ S :=
      ⟨z.property, (show dist z.val a.val < (r / 2) / 2 from hzball).le.trans (by linarith)⟩
    by_contra hn
    apply hznot
    refine mem_iUnion₂.mpr ⟨connectedComponentIn S z.val, ⟨⟨z.val, hzV, rfl⟩, ?_⟩,
      mem_connectedComponentIn hzS⟩
    exact fun h => hn ((mem_singleton_iff.mp h) ▸ mem_connectedComponentIn hzS)
  refine ⟨Subtype.val ⁻¹' C, Filter.mem_of_superset (hopen.mem_nhds ?_) hsub, ?_, ?_⟩
  · exact ⟨mem_ball_self (by positivity), hanot⟩
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset]
    · exact isPreconnected_connectedComponentIn
    · exact (connectedComponentIn_subset S a.val).trans (inter_subset_left.trans
        (show K ⊆ range (Subtype.val : K → Plane) by simp))
  · intro z hz
    apply hball
    have hzs := (connectedComponentIn_subset S a.val) hz
    exact (show dist z.val a.val ≤ r / 2 from hzs.2).trans_lt (by linarith)

private inductive Polygon (K : Set Plane) (ε : ℝ) :
    (x y : K) → Path x.val y.val → Prop
  | segment {x y : K} (U : Set K) (ho : IsOpen U) (hc : IsPreconnected U)
      (hx : x ∈ U) (hy : y ∈ U) (hd : ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ ε) :
      Polygon K ε x y (Path.segment x.val y.val)
  | trans {x y z : K} {p : Path x.val y.val} {q : Path y.val z.val} :
      Polygon K ε x y p → Polygon K ε y z q → Polygon K ε x z (p.trans q)

private lemma segment_range_subset {A : Set Plane} (hc : Convex ℝ A)
    {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) : range (Path.segment x y) ⊆ A := by
  rw [Path.range_segment]
  exact hc.segment_subset hx hy

private lemma small_connected_neighborhood {K : Set Plane} [LocallyConnectedSpace K]
    {U : Set K} (ho : IsOpen U) {z : K} (hz : z ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set K, V ⊆ U ∧ IsOpen V ∧ z ∈ V ∧ IsPreconnected V ∧
      ∀ a ∈ V, ∀ b ∈ V, dist a b ≤ ε := by
  obtain ⟨V, hV, hVo, hzV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance z (U ∩ ball z (ε / 2))
      ((ho.inter isOpen_ball).mem_nhds ⟨hz, mem_ball_self (by positivity)⟩)
  refine ⟨V, hV.trans inter_subset_left, hVo, hzV, hVc.isPreconnected, ?_⟩
  intro a ha b hb
  have ha' := mem_ball.mp (hV ha).2
  have hb' := mem_ball.mp (hV hb).2
  have ht := dist_triangle_right a b z
  linarith

-- Small connected open sets in a connected set give a chain of short segments.
private lemma polygon_in_convex {K : Set Plane} [LocallyConnectedSpace K]
    {U : Set K} (ho : IsOpen U) (hc : IsPreconnected U)
    {A : Set Plane} (hA : Convex ℝ A) (hUA : MapsTo Subtype.val U A)
    {x y : K} (hx : x ∈ U) (hy : y ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Path x.val y.val, Polygon K ε x y p ∧ range p ⊆ A := by
  let R : Set U := {z | ∃ p : Path x.val z.val.val, Polygon K ε x z.val p ∧ range p ⊆ A}
  have local_step (z : U) :
      ∃ V : Set U, IsOpen V ∧ z ∈ V ∧ (∀ u ∈ V, ∀ v ∈ V, u ∈ R → v ∈ R) := by
    obtain ⟨V, hVU, hVo, hzV, hVc, hVd⟩ :=
      small_connected_neighborhood ho z.property hε
    refine ⟨Subtype.val ⁻¹' V, hVo.preimage continuous_subtype_val, hzV, ?_⟩
    rintro u hu v hv ⟨p, hp, hpA⟩
    refine ⟨p.trans (Path.segment u.val.val v.val.val),
      hp.trans (.segment V hVo hVc hu hv hVd), ?_⟩
    rw [Path.trans_range]
    exact union_subset hpA (segment_range_subset hA (hUA (hVU hu)) (hUA (hVU hv)))
  have hRo : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨V, hVo, hzV, hstep⟩ := local_step z
    exact Filter.mem_of_superset (hVo.mem_nhds hzV) (fun v hv => hstep z hzV v hv hz)
  have hRc : IsClosed R := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨V, hVo, hzV, hstep⟩ := local_step z
    exact Filter.mem_of_superset (hVo.mem_nhds hzV) (fun v hv hvR => hz (hstep v hv z hzV hvR))
  have hRx : (⟨x, hx⟩ : U) ∈ R := by
    obtain ⟨V, hVU, hVo, hxV, hVc, hVd⟩ := small_connected_neighborhood ho hx hε
    exact ⟨Path.segment x.val x.val, .segment V hVo hVc hxV hxV hVd,
      segment_range_subset hA (hUA hx) (hUA hx)⟩
  let : PreconnectedSpace U := Subtype.preconnectedSpace hc
  have hfull := (show IsClopen R from ⟨hRc, hRo⟩).eq_univ ⟨⟨x, hx⟩, hRx⟩
  have hey : (⟨y, hy⟩ : U) ∈ R := by rw [hfull]; trivial
  exact hey

private lemma Polygon.refine {K : Set Plane} [LocallyConnectedSpace K]
    {ε δ : ℝ} (hδ : 0 < δ) {x y : K} {p : Path x.val y.val} (hp : Polygon K ε x y p) :
    ∃ q : Path x.val y.val, Polygon K δ x y q ∧ ∀ t, dist (p t) (q t) ≤ 2 * ε := by
  induction hp with
  | @segment x y U ho hc hx hy hd =>
    have hUA : MapsTo Subtype.val U (closedBall x.val ε) := fun z hz => hd z hz x hx
    obtain ⟨q, hq, hqB⟩ := polygon_in_convex ho hc (convex_closedBall _ _) hUA hx hy hδ
    refine ⟨q, hq, fun t => ?_⟩
    have hpB := segment_range_subset (convex_closedBall x.val ε)
      (hUA hx) (hUA hy) (mem_range_self t)
    have hqBt := hqB (mem_range_self t)
    exact (dist_triangle_right _ _ x.val).trans (by
      have hp' := mem_closedBall.mp hpB
      have hq' := mem_closedBall.mp hqBt
      linarith)
  | trans hp hq ihp ihq =>
    obtain ⟨p', hp', hpp⟩ := ihp
    obtain ⟨q', hq', hqq⟩ := ihq
    refine ⟨p'.trans q', hp'.trans hq', fun t => ?_⟩
    simp only [Path.trans_apply]
    split_ifs
    · exact hpp _
    · exact hqq _

private lemma Polygon.near {K : Set Plane}
    {ε : ℝ} {x y : K} {p : Path x.val y.val} (hp : Polygon K ε x y p) :
    ∀ t, infDist (p t) K ≤ ε := by
  induction hp with
  | @segment x y U ho hc hx hy hd =>
    intro t
    have hUA : MapsTo Subtype.val U (closedBall x.val ε) := fun z hz => hd z hz x hx
    have hp := segment_range_subset (convex_closedBall x.val ε)
      (hUA hx) (hUA hy) (mem_range_self t)
    exact (infDist_le_dist_of_mem x.property).trans (mem_closedBall.mp hp)
  | trans hp hq ihp ihq =>
    intro t
    rw [Path.trans_apply]
    split_ifs
    · exact ihp _
    · exact ihq _

-- Successive refinements converge uniformly to a path in the closed set.
private lemma path_of_locally_connected {K : Set Plane} (hc : IsCompact K)
    [ConnectedSpace K] [LocallyConnectedSpace K] (x y : K) :
    ∃ p : Path x.val y.val, range p ⊆ K := by
  have hbound : ∀ a b : K, dist a b ≤ diam K :=
    fun a b => dist_le_diam_of_mem hc.isBounded a.property b.property
  let C := diam K + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos diam_nonneg zero_lt_one
  let ε (n : ℕ) := C * (1 / 2 : ℝ)^n
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let P (n : ℕ) := {p : Path x.val y.val // Polygon K (ε n) x y p}
  have hstart : P 0 := ⟨Path.segment x.val y.val, .segment univ isOpen_univ isPreconnected_univ
    trivial trivial (fun a _ b _ => (hbound a b).trans (by simp [ε, C]))⟩
  have hstep (n : ℕ) (p : P n) : ∃ q : P (n + 1), ∀ t, dist (p.val t) (q.val t) ≤ 2 * ε n := by
    obtain ⟨q, hq, hdist⟩ := p.property.refine (hε (n + 1))
    exact ⟨⟨q, hq⟩, hdist⟩
  choose next hnext using hstep
  let p : (n : ℕ) → P n := Nat.rec hstart next
  let f (n : ℕ) : C(I, Plane) := (p n).val.toContinuousMap
  have hf : CauchySeq f := by
    refine cauchySeq_of_le_geometric (1 / 2) (2 * C) (by norm_num) fun n => ?_
    have hb : dist (f n) (f (n + 1)) ≤ 2 * ε n :=
      (ContinuousMap.dist_le (by positivity : 0 ≤ 2 * ε n)).mpr (hnext n (p n))
    simpa [ε, mul_assoc] using hb
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hf
  have heval (t : I) : Filter.Tendsto (fun n => f n t) Filter.atTop (𝓝 (g t)) :=
    ((continuous_eval_const t).tendsto g).comp hg
  have hends (t : I) (z : Plane) (he : ∀ n, f n t = z) : g t = z :=
    tendsto_nhds_unique (heval t) (by simp only [he]; exact tendsto_const_nhds)
  refine ⟨⟨g, hends 0 _ (fun n => (p n).val.source), hends 1 _ (fun n => (p n).val.target)⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hl := (continuous_infDist_pt (s := K)).tendsto (g t) |>.comp (heval t)
  have he : Filter.Tendsto ε Filter.atTop (𝓝 0) := by
    simpa [ε] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (show |(1 / 2 : ℝ)| < 1 by norm_num)).const_mul C
  have h0 := le_of_tendsto_of_tendsto hl he
    (Filter.Eventually.of_forall fun n => (p n).property.near t)
  exact (hc.isClosed.mem_iff_infDist_zero ⟨x.val, x.property⟩).mpr
    (le_antisymm h0 infDist_nonneg)

private lemma exists_maximal_constraints {X B : Type*} [TopologicalSpace X] [T2Space X]
    {F : Set X} (hF : IsCompact F) (hne : F.Nonempty)
    (Q : B → Set X) (hQ : ∀ b, IsClosed (Q b)) :
    ∃ x ∈ F, ∀ y ∈ F, {b | x ∈ Q b} ⊆ {b | y ∈ Q b} →
      {b | y ∈ Q b} ⊆ {b | x ∈ Q b} := by
  let W (S : Set B) := F ∩ ⋂ b : S, Q b.val
  let P : Set (Set B) := {S | (W S).Nonempty}
  have hw (S : Set B) (x : X) : x ∈ W S ↔ x ∈ F ∧ ∀ b ∈ S, x ∈ Q b := by
    simp [W]
  have hwc (S : Set B) : IsCompact (W S) :=
    hF.inter_right (isClosed_iInter fun b => hQ b.val)
  have hanti : Antitone W := by
    intro S T hST x hx
    exact (hw S x).mpr ⟨((hw T x).mp hx).1, fun b hb => ((hw T x).mp hx).2 b (hST hb)⟩
  have hP : (∅ : Set B) ∈ P := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (hw _ _).mpr ⟨hx, by simp⟩⟩
  obtain ⟨M, _, hM⟩ := zorn_subset_nonempty P (fun c hc hch hcn => by
    let : Nonempty c := hcn.to_subtype
    have hd : Directed (· ⊇ ·) (fun S : c => W S.val) := by
      intro A B
      obtain ⟨D, hDc, hAD, hBD⟩ := hch.directedOn A.val A.property B.val B.property
      exact ⟨⟨D, hDc⟩, hanti hAD, hanti hBD⟩
    obtain ⟨x, hxi⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun S : c => W S.val) hd (fun S => hc S.property)
      (fun S => hwc S.val) (fun S => (hwc S.val).isClosed)
    refine ⟨⋃₀ c, ⟨x, (hw _ _).mpr ⟨?_, ?_⟩⟩, fun S hS => subset_sUnion_of_mem hS⟩
    · obtain ⟨S, hS⟩ := hcn
      exact ((hw S x).mp (mem_iInter.mp hxi ⟨S, hS⟩)).1
    · intro b hb
      obtain ⟨S, hS, hbS⟩ := mem_sUnion.mp hb
      exact ((hw S x).mp (mem_iInter.mp hxi ⟨S, hS⟩)).2 b hbS) ∅ hP
  obtain ⟨x, hx⟩ := hM.prop
  obtain ⟨hxF, hxM⟩ := (hw M x).mp hx
  refine ⟨x, hxF, fun y hy hxy => ?_⟩
  have hYP : {b | y ∈ Q b} ∈ P := ⟨y, (hw _ _).mpr ⟨hy, fun _ hb => hb⟩⟩
  exact (hM.le_of_ge hYP (fun _ hb => hxy (hxM _ hb))).trans (fun b hb => hxM b hb)

private noncomputable def flatten (g : I → Plane) (a b : I) (t : I) : Plane :=
  if t ∈ Icc a b then g a else g t

private lemma flatten_value {g : I → Plane} {a b t : I} :
    flatten g a b t = g t ∨ flatten g a b t = g a := by
  by_cases ht : t ∈ Icc a b
  · exact Or.inr (by simp [flatten, ht])
  · exact Or.inl (by simp [flatten, ht])

private lemma flatten_endpoints {g : I → Plane} {a b : I} (h : g a = g b) :
    flatten g a b 0 = g 0 ∧ flatten g a b 1 = g 1 := by
  constructor
  · by_cases ht : (0 : I) ∈ Icc a b
    · have ha : a = 0 := le_antisymm ht.1 (unitInterval.nonneg a)
      simp [flatten, ha]
    · simp [flatten, ht]
  · by_cases ht : (1 : I) ∈ Icc a b
    · have hb : b = 1 := le_antisymm (unitInterval.le_one b) ht.2
      rw [flatten, if_pos ht]
      exact hb ▸ h
    · simp [flatten, ht]

-- Outside a collapsed loop, distances are realized by times no farther apart.
private lemma flatten_pair {g : I → Plane} {a b s t : I} (h : g a = g b) (hst : s ≤ t) :
    flatten g a b s = flatten g a b t ∨
      ∃ u ∈ Icc s t, ∃ v ∈ Icc s t, flatten g a b s = g u ∧ flatten g a b t = g v := by
  by_cases hs : s ∈ Icc a b <;> by_cases ht : t ∈ Icc a b
  · exact Or.inl (by simp [flatten, hs, ht])
  · have hb : b < t := lt_of_not_ge (fun hb => ht ⟨hs.1.trans hst, hb⟩)
    exact Or.inr ⟨b, ⟨hs.2, hb.le⟩, t, ⟨hst, le_rfl⟩, by simp [flatten, hs, h],
      by simp [flatten, ht]⟩
  · have ha : s < a := lt_of_not_ge (fun ha => hs ⟨ha, hst.trans ht.2⟩)
    exact Or.inr ⟨s, ⟨le_rfl, hst⟩, a, ⟨ha.le, ht.1⟩, by simp [flatten, hs],
      by simp [flatten, ht]⟩
  · exact Or.inr ⟨s, ⟨le_rfl, hst⟩, t, ⟨hst, le_rfl⟩, by simp [flatten, hs],
      by simp [flatten, ht]⟩

private lemma interval_dist_le {s t u v : I} (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) :
    dist u v ≤ dist s t := by
  change dist (u : ℝ) (v : ℝ) ≤ dist (s : ℝ) (t : ℝ)
  change (s : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ (t : ℝ) at hu
  change (s : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (t : ℝ) at hv
  simp only [Real.dist_eq]
  rw [abs_of_nonpos (sub_nonpos.mpr (hu.1.trans hu.2))]
  exact abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩

-- A minimal path with the original modulus of continuity has interval fibers.
private lemma path_with_interval_fibers {K : Set Plane} (hc : IsCompact K)
    {x y : Plane} (p : Path x y) (hp : range p ⊆ K) :
    ∃ g : Path x y, range g ⊆ K ∧
      ∀ a b t : I, a ≤ t → t ≤ b → g a = g b → g t = g a := by
  classical
  let P : Set (I → Plane) := {g | ∀ t, g t ∈ K}
  let E : Set (I → Plane) := {g | g 0 = x ∧ g 1 = y}
  let U : Set (I → Plane) := {g | ∀ δ ε : ℝ,
    (∀ s t : I, dist s t ≤ δ → dist (p s) (p t) ≤ ε) →
    ∀ s t : I, dist s t ≤ δ → dist (g s) (g t) ≤ ε}
  let F := P ∩ E ∩ U
  have hE : IsClosed E :=
    (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq (continuous_apply 1) continuous_const)
  have hU : IsClosed U := by
    dsimp [U]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun δ => isClosed_iInter fun ε => isClosed_iInter fun _ =>
      isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const
  have hF : IsCompact F :=
    ((isCompact_pi_infinite fun _ : I => hc).inter_right hE).inter_right hU
  have hpF : (p : I → Plane) ∈ F := ⟨⟨fun t => hp (mem_range_self t), p.source, p.target⟩,
    fun _ _ h => h⟩
  let Q (b : I × I × ℝ) : Set (I → Plane) :=
    {g | ∀ s ∈ Icc b.1 b.2.1, ∀ t ∈ Icc b.1 b.2.1, dist (g s) (g t) ≤ b.2.2}
  have hQ (b : I × I × ℝ) : IsClosed (Q b) := by
    dsimp [Q]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun t =>
      isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const
  obtain ⟨g, ⟨⟨hgP, hgE⟩, hgU⟩, hgmin⟩ :=
    exists_maximal_constraints hF ⟨p, hpF⟩ Q hQ
  have hg_cont : Continuous g := by
    apply UniformContinuous.continuous
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous p.continuous) (ε / 2) (by positivity)
    refine ⟨δ / 2, by positivity, fun s t hst => ?_⟩
    exact (hgU (δ / 2) (ε / 2) (fun u v huv => (hmod (huv.trans_lt (by linarith))).le)
      s t hst.le).trans_lt (by linarith)
  have hconv : ∀ a b t : I, a ≤ t → t ≤ b → g a = g b → g t = g a := by
    intro a b t hat htb hab
    let h := flatten g a b
    have hAB : a ≤ b := hat.trans htb
    have hdist (s t : I) (hst : s ≤ t) (c : ℝ)
        (hc : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, dist (g u) (g v) ≤ c) :
        dist (h s) (h t) ≤ c := by
      rcases flatten_pair hab hst with he | ⟨u, hu, v, hv, hs, ht⟩
      · change h s = h t at he
        rw [he, dist_self]
        simpa using hc s ⟨le_rfl, hst⟩ s ⟨le_rfl, hst⟩
      · change h s = g u at hs
        change h t = g v at ht
        rw [hs, ht]
        exact hc u hu v hv
    have hswap (s t : I) (c : ℝ)
        (hc : ∀ u ∈ Icc (min s t) (max s t), ∀ v ∈ Icc (min s t) (max s t),
          dist (g u) (g v) ≤ c) : dist (h s) (h t) ≤ c := by
      rcases le_total s t with hst | hts
      · exact hdist s t hst c (by simpa [min_eq_left hst, max_eq_right hst] using hc)
      · rw [dist_comm]
        exact hdist t s hts c (by simpa [min_eq_right hts, max_eq_left hts] using hc)
    have hP : h ∈ P := by
      intro s
      rcases flatten_value (g := g) (a := a) (b := b) (t := s) with hs | hs
      · change flatten g a b s ∈ K
        rw [hs]
        exact hgP s
      · change flatten g a b s ∈ K
        rw [hs]
        exact hgP a
    have hE : h ∈ E := by
      obtain ⟨h0, h1⟩ := flatten_endpoints hab
      exact ⟨h0.trans hgE.1, h1.trans hgE.2⟩
    have hU : h ∈ U := by
      intro δ ε hpδε s t hst
      apply hswap
      intro u hu v hv
      apply hgU δ ε hpδε u v
      refine (interval_dist_le hu hv).trans ?_
      rcases le_total s t with hle | hle
      · simpa [min_eq_left hle, max_eq_right hle] using hst
      · simpa [min_eq_right hle, max_eq_left hle, dist_comm t s] using hst
    have hle : {b | g ∈ Q b} ⊆ {b | h ∈ Q b} := by
      intro ⟨l, r, c⟩ hb s hs t ht
      apply hswap
      intro u hu v hv
      exact hb u ⟨(le_min hs.1 ht.1).trans hu.1, hu.2.trans (max_le hs.2 ht.2)⟩
        v ⟨(le_min hs.1 ht.1).trans hv.1, hv.2.trans (max_le hs.2 ht.2)⟩
    have hzero : (a, b, 0) ∈ {c | h ∈ Q c} := by
      intro s hs t ht
      change dist (flatten g a b s) (flatten g a b t) ≤ 0
      simp [flatten, hs, ht]
    have hret := hgmin h ⟨⟨hP, hE⟩, hU⟩ hle hzero
    exact dist_eq_zero.mp (le_antisymm (hret t ⟨hat, htb⟩ a ⟨le_rfl, hAB⟩) dist_nonneg)
  exact ⟨⟨⟨g, hg_cont⟩, hgE.1, hgE.2⟩, by rintro _ ⟨t, rfl⟩; exact hgP t, hconv⟩

private lemma infDist_prefix_continuous {g : I → Plane} (hg : Continuous g) (z : Plane) :
    Continuous (fun t : I => infDist z (g '' Iic t)) := by
  let A (t : I) := g '' Iic t
  have hA (t : I) : IsCompact (A t) := isClosed_Iic.isCompact.image hg
  have hne (t : I) : (A t).Nonempty := ⟨g t, mem_image_of_mem g (mem_Iic.mpr le_rfl)⟩
  apply Metric.continuous_iff.mpr
  intro t ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hg) ε hε
  have hle (s t : I) (hst : dist s t < δ) :
      infDist z (A t) < infDist z (A s) + ε := by
    obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := (hA s).exists_infDist_eq_dist (hne s) z
    let v : I := min u t
    have hv : g v ∈ A t := mem_image_of_mem g (mem_Iic.mpr (min_le_right _ _))
    have hmin : LipschitzWith 1 (fun t : ℝ => min (u : ℝ) t) :=
      LipschitzWith.id.const_min _
    have hdist : dist u v ≤ dist s t := by
      have hus : (u : ℝ) ≤ (s : ℝ) := hu
      change dist (u : ℝ) (min (u : ℝ) (t : ℝ)) ≤ dist (s : ℝ) (t : ℝ)
      simpa [min_eq_left hus] using hmin.dist_le_mul (s : ℝ) (t : ℝ)
    have hclose := hmod (hdist.trans_lt hst)
    calc
      infDist z (A t) ≤ dist z (g v) := infDist_le_dist_of_mem hv
      _ ≤ dist z (g u) + dist (g u) (g v) := dist_triangle _ _ _
      _ < infDist z (A s) + ε := by rw [he]; linarith
  refine ⟨δ, hδ, fun s hs => ?_⟩
  change dist (infDist z (A s)) (infDist z (A t)) < ε
  rw [Real.dist_eq, abs_lt]
  have hst := hle s t hs
  have hts := hle t s (by rwa [dist_comm])
  exact ⟨by linarith, by linarith⟩

-- A weighted sum of distances to compact prefixes strictly orders the distinct fibers.
private lemma real_parameter {x y : Plane} (g : Path x y)
    (hconv : ∀ a b t : I, a ≤ t → t ≤ b → g a = g b → g t = g a) :
    ∃ f : I → ℝ, Continuous f ∧ Monotone f ∧ ∀ s t, f s = f t ↔ g s = g t := by
  let A (t : I) : Set Plane := g '' Iic t
  let d (n : ℕ) (t : I) := infDist (g (denseSeq I n)) (A t)
  let w (n : ℕ) := (1 / 2 : ℝ)^n
  let D := diam (range g)
  let f (t : I) := ∑' n : ℕ, w n * (-d n t)
  have hc : IsCompact (range g) := isCompact_range g.continuous
  have hA (t : I) : IsCompact (A t) := isClosed_Iic.isCompact.image g.continuous
  have hne (t : I) : (A t).Nonempty := ⟨g t, mem_image_of_mem g (mem_Iic.mpr le_rfl)⟩
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have hb (n : ℕ) (t : I) : ‖w n * (-d n t)‖ ≤ w n * D := by
    rw [norm_mul, Real.norm_of_nonneg (hw n).le, norm_neg, Real.norm_of_nonneg infDist_nonneg]
    exact mul_le_mul_of_nonneg_left
      ((infDist_le_dist_of_mem (mem_image_of_mem g (mem_Iic.mpr (show (0 : I) ≤ t from unitInterval.nonneg t)))).trans
        (dist_le_diam_of_mem hc.isBounded (mem_range_self _) (mem_range_self _))) (hw n).le
  have hsum : Summable (fun n : ℕ => w n * D) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_right D
  have hsumm (t : I) : Summable (fun n => w n * (-d n t)) :=
    Summable.of_norm_bounded hsum (fun n => hb n t)
  have hf : Continuous f :=
    continuous_tsum (fun n => continuous_const.mul (infDist_prefix_continuous g.continuous _).neg)
      hsum hb
  have hle (s t : I) (hst : s ≤ t) (n : ℕ) : w n * (-d n s) ≤ w n * (-d n t) := by
    apply mul_le_mul_of_nonneg_left _ (hw n).le
    exact neg_le_neg (infDist_le_infDist_of_subset (image_mono (Iic_subset_Iic.mpr hst)) (hne s))
  have hmono : Monotone f := fun s t hst =>
    (hsumm s).tsum_le_tsum (hle s t hst) (hsumm t)
  have hs (s t : I) (hst : s ≤ t) : f s = f t ↔ g s = g t := by
    constructor
    · intro he
      by_contra hgt
      have hnot : g t ∉ A s := by
        rintro ⟨u, hu, hut⟩
        exact hgt ((hconv u t s (mem_Iic.mp hu) hst hut).trans hut)
      let V : Set I := {v | infDist (g v) (A t) < infDist (g v) (A s)}
      have hV : IsOpen V := isOpen_lt ((continuous_infDist_pt (s := A t)).comp g.continuous)
        ((continuous_infDist_pt (s := A s)).comp g.continuous)
      have htV : t ∈ V := by
        change infDist (g t) (A t) < infDist (g t) (A s)
        rw [infDist_zero_of_mem (mem_image_of_mem g (mem_Iic.mpr le_rfl))]
        exact ((hA s).isClosed.notMem_iff_infDist_pos (hne s)).mp hnot
      obtain ⟨_, hn, ⟨n, rfl⟩⟩ :=
        (denseRange_denseSeq I).inter_open_nonempty V hV ⟨t, htV⟩
      have hlt : w n * (-d n s) < w n * (-d n t) :=
        mul_lt_mul_of_pos_left (neg_lt_neg hn) (hw n)
      exact ((hsumm s).tsum_lt_tsum (hle s t hst) hlt (hsumm t)).ne he
    · intro he
      have hAst : A t = A s := by
        apply Subset.antisymm _ (image_mono (Iic_subset_Iic.mpr hst))
        rintro _ ⟨u, hu, rfl⟩
        rcases le_total u s with hus | hsu
        · exact mem_image_of_mem g (mem_Iic.mpr hus)
        · exact ⟨s, mem_Iic.mpr le_rfl, (hconv s t u hsu (mem_Iic.mp hu) he).symm⟩
      simp [f, d, hAst]
  refine ⟨f, hf, hmono, fun s t => ?_⟩
  rcases le_total s t with hst | hts
  · exact hs s t hst
  · simpa only [eq_comm] using hs t s hts

private lemma injective_path_of_interval_fibers {x y : Plane} (hxy : x ≠ y)
    (g : Path x y)
    (hconv : ∀ a b t : I, a ≤ t → t ≤ b → g a = g b → g t = g a) :
    ∃ p : Path x y, Function.Injective p ∧ range p ⊆ range g := by
  obtain ⟨f, hf, hm, he⟩ := real_parameter g hconv
  have hlt : f 0 < f 1 := by
    refine lt_of_le_of_ne (hm (unitInterval.nonneg 1)) (fun h => hxy ?_)
    exact g.source.symm.trans (((he 0 1).mp h).trans g.target)
  let F (t : I) := (f t - f 0) / (f 1 - f 0)
  have hden : 0 < f 1 - f 0 := sub_pos.mpr hlt
  have hF (t : I) : F t ∈ I := by
    refine ⟨div_nonneg (sub_nonneg.mpr (hm (unitInterval.nonneg t))) hden.le, ?_⟩
    exact (div_le_one hden).mpr (sub_le_sub_right (hm (unitInterval.le_one t)) _)
  let v (t : I) : I := ⟨F t, hF t⟩
  have hv : Continuous v := (hf.sub continuous_const |>.div_const _).subtype_mk hF
  have hv0 : v 0 = 0 := by apply Subtype.ext; simp [v, F]
  have hv1 : v 1 = 1 := by apply Subtype.ext; simp [v, F, hden.ne']
  have hv_eq (s t : I) : v s = v t ↔ g s = g t := by
    rw [← he s t]
    constructor
    · intro h
      have hFst : F s = F t := congrArg Subtype.val h
      have hh := (div_left_inj' hden.ne').mp hFst
      linarith
    · intro h
      exact Subtype.ext (show F s = F t from by unfold F; rw [h])
  have hv_surj : Function.Surjective v := by
    intro t
    have ht : t ∈ Icc (v 0) (v 1) := by rw [hv0, hv1]; exact ⟨unitInterval.nonneg t, unitInterval.le_one t⟩
    obtain ⟨s, _, hst⟩ := isPreconnected_univ.intermediate_value
      (mem_univ (0 : I)) (mem_univ 1) hv.continuousOn ht
    exact ⟨s, hst⟩
  let q : I → Plane := g ∘ Function.surjInv hv_surj
  have hqv (t : I) : q (v t) = g t :=
    (hv_eq _ _).mp (Function.rightInverse_surjInv hv_surj (v t))
  have hq : Continuous q := by
    apply (IsQuotientMap.of_surjective_continuous hv_surj hv).continuous_iff.mpr
    convert g.continuous using 1
    exact funext hqv
  refine ⟨⟨⟨q, hq⟩, ?_, ?_⟩, ?_, ?_⟩
  · change q 0 = x
    rw [← hv0, hqv, g.source]
  · change q 1 = y
    rw [← hv1, hqv, g.target]
  · intro s t h
    change q s = q t at h
    obtain ⟨s, rfl⟩ := hv_surj s
    obtain ⟨t, rfl⟩ := hv_surj t
    exact (hv_eq _ _).mpr ((hqv s).symm.trans (h.trans (hqv t)))
  · rintro _ ⟨t, rfl⟩
    exact mem_range_self (Function.surjInv hv_surj t)

theorem OMA.solution : type_of% @OMA.S_mo_467162.main := by
  intro K hK hconn hμ x hx y hy hxy
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hconn
  let : LocallyConnectedSpace K := locally_connected_of_frontier hK hconn hμ
  obtain ⟨p, hp⟩ := path_of_locally_connected hK ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g, hg, hfibers⟩ := path_with_interval_fibers hK p hp
  obtain ⟨q, hq, hqg⟩ := injective_path_of_interval_fibers hxy g hfibers
  exact ⟨q, hq, hqg.trans hg⟩
