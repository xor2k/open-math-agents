import OMAStatements.S_mo_88503

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_88503

private theorem component_iff {ι : Type} (D : ℝ) (x : ι → Plane) (S : Finset ι) :
    isComponent D x S ↔
      (geometricGraph D (fun i : S => x i)).Connected ∧
        ∀ j : {j // j ∉ S}, x j ∈ avoidance D (fun i : S => x i) := by
  let G := geometricGraph D x
  have hind : G.induce (S : Set ι) = geometricGraph D (fun i : S => x i) := by
    ext i j
    change ((i : ι) ≠ (j : ι) ∧ dist (x i) (x j) ≤ D) ↔
      (i ≠ j ∧ dist (x i) (x j) ≤ D)
    simp only [ne_eq, Subtype.coe_inj]
  rw [← hind]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨?_, ?_⟩
    · exact (congrArg (fun s : Set ι => (G.induce s).Connected) hC).mp
        C.connected_toSimpleGraph
    · intro j i
      apply lt_of_not_ge
      intro hd
      have hh : G.Adj i j := ⟨fun h => j.property (h ▸ i.property), hd⟩
      have hi : (i : ι) ∈ C.supp := hC.symm ▸ i.property
      have hj : (j : ι) ∈ C.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hi ⊢
        exact (SimpleGraph.ConnectedComponent.sound hh.reachable).symm.trans hi
      apply j.property
      change (j : ι) ∈ (S : Set ι)
      simpa only [← hC] using hj
  · rintro ⟨hc, havoid⟩
    have hclosed {a b : ι} (ha : a ∈ S) (hab : G.Adj a b) : b ∈ S := by
      by_contra hb
      exact (not_lt_of_ge hab.2) (havoid ⟨b, hb⟩ ⟨a, ha⟩)
    have hwalk {a b : ι} (w : G.Walk a b) : a ∈ S → b ∈ S := by
      induction w with
      | nil => exact id
      | cons h _ ih => exact fun hm => ih (hclosed hm h)
    let e : G.induce (S : Set ι) →g G := ⟨Subtype.val, fun h => h⟩
    obtain ⟨a⟩ := hc.nonempty
    refine ⟨G.connectedComponentMk a, ?_⟩
    ext b
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    constructor
    · rintro ⟨w⟩
      exact hwalk w.reverse a.property
    · intro hb
      obtain ⟨w⟩ := hc ⟨b, hb⟩ a
      exact ⟨w.map e⟩

private theorem measurable_graph_event {ι : Type} [Fintype ι] (D : ℝ)
    (P : SimpleGraph ι → Prop) :
    MeasurableSet {x : ι → Plane | P (geometricGraph D x)} := by
  classical
  have h (G : SimpleGraph ι) (i j : ι) :
      MeasurableSet {x : ι → Plane | (geometricGraph D x).Adj i j ↔ G.Adj i j} := by
    have ha : MeasurableSet {x : ι → Plane | (geometricGraph D x).Adj i j} := by
      by_cases hij : i = j
      · subst j
        simp [geometricGraph]
      · have hi : Measurable (fun x : ι → Plane => x i) := measurable_pi_apply i
        have hj : Measurable (fun x : ι → Plane => x j) := measurable_pi_apply j
        change MeasurableSet {x : ι → Plane | i ≠ j ∧ dist (x i) (x j) ≤ D}
        simpa only [ne_eq, hij, not_false_eq_true, true_and] using
          measurableSet_le (hi.dist hj) (measurable_const (a := D))
    by_cases hG : G.Adj i j
    · simpa only [hG, iff_true] using ha
    · simp only [hG, iff_false]
      exact ha.compl
  rw [show {x : ι → Plane | P (geometricGraph D x)} =
      ⋃ G : {G : SimpleGraph ι // P G}, ⋂ i, ⋂ j,
        {x : ι → Plane | (geometricGraph D x).Adj i j ↔ G.val.Adj i j} by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
    constructor
    · intro hx
      exact ⟨_, hx, fun _ _ => Iff.rfl⟩
    · rintro ⟨G, hG, he⟩
      have heq : geometricGraph D x = G := SimpleGraph.ext
        (funext fun i => funext fun j => propext (he i j))
      rwa [heq]]
  exact MeasurableSet.iUnion (fun G => MeasurableSet.iInter (fun i =>
    MeasurableSet.iInter (h G.val i)))

private theorem measurable_component {N : ℕ} (D : ℝ) (S : Finset (Fin N)) :
    MeasurableSet {x : Fin N → Plane | isComponent D x S} :=
  measurable_graph_event D (fun G => ∃ C : G.ConnectedComponent, C.supp = (S : Set (Fin N)))

private theorem component_integral {N : ℕ} (D : ℝ) (S : Finset (Fin N))
    (μ : Measure Plane) [IsFiniteMeasure μ] :
    (∫⁻ x, Set.indicator {x | isComponent D x S} 1 x
      ∂Measure.pi (fun _ : Fin N => μ)) =
      ∫⁻ y, Set.indicator {y : (↑S : Type) → Plane | (geometricGraph D y).Connected}
        (fun y => μ (avoidance D y) ^ (N - S.card)) y
        ∂Measure.pi (fun _ : (↑S : Type) => μ) := by
  classical
  let T := {j : Fin N // j ∉ S}
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Plane) (· ∈ S)
  let A : Set ((S → Plane) × (T → Plane)) :=
    {p | (geometricGraph D p.1).Connected ∧ ∀ j, p.2 j ∈ avoidance D p.1}
  have hA : MeasurableSet A := by
    refine ((measurable_graph_event D (fun G : SimpleGraph S => G.Connected)).preimage
      measurable_fst).inter ?_
    have heq : {p : (S → Plane) × (T → Plane) | ∀ j, p.2 j ∈ avoidance D p.1} =
        ⋂ j : T, ⋂ i : S, {p : (S → Plane) × (T → Plane) |
          D < dist (p.1 i) (p.2 j)} := by
      ext p
      simp [avoidance]
    change MeasurableSet {p : (S → Plane) × (T → Plane) |
      ∀ j, p.2 j ∈ avoidance D p.1}
    rw [heq]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
    exact measurableSet_lt measurable_const
      (((measurable_pi_apply i).comp measurable_fst).dist
        ((measurable_pi_apply j).comp measurable_snd))
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) (· ∈ S)
  have hevent (x : Fin N → Plane) : e x ∈ A ↔ isComponent D x S :=
    (component_iff D x S).symm
  have hcard : Fintype.card T = N - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  calc
    _ = ∫⁻ x, A.indicator 1 (e x) ∂Measure.pi (fun _ : Fin N => μ) := by
      apply lintegral_congr
      intro x
      by_cases hx : isComponent D x S
      · simp [Set.indicator_of_mem, hx, (hevent x).2 hx]
      · simp [Set.indicator_of_notMem, hx, mt (hevent x).1 hx]
    _ = ∫⁻ p, A.indicator 1 p
        ∂(Measure.pi (fun _ : S => μ)).prod (Measure.pi (fun _ : T => μ)) := by
      have hpi : @Measure.pi S (fun _ => Plane) (Subtype.fintype (· ∈ S)) _
          (fun _ => μ) = Measure.pi (fun _ : S => μ) :=
        congrArg (fun inst : Fintype S => @Measure.pi S (fun _ => Plane) inst _
          (fun _ => μ)) (Subsingleton.elim _ _)
      have h := he.lintegral_comp_emb e.measurableEmbedding (A.indicator 1)
      rw [hpi] at h
      exact h
    _ = ∫⁻ y, ∫⁻ z, A.indicator 1 (y, z) ∂Measure.pi (fun _ : T => μ)
        ∂Measure.pi (fun _ : S => μ) :=
      lintegral_prod _ (measurable_const.indicator hA).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      by_cases hy : (geometricGraph D y).Connected
      · have hy' : y ∈ {y : S → Plane | (geometricGraph D y).Connected} := hy
        rw [Set.indicator_of_mem hy']
        let B : Set (T → Plane) := Set.pi Set.univ (fun _ => avoidance D y)
        have hB : MeasurableSet B := by
          apply MeasurableSet.pi Set.countable_univ
          intro j _
          have h : avoidance D y = ⋂ i : S, {z | D < dist (y i) z} := by
            ext z
            simp [avoidance]
          rw [h]
          exact MeasurableSet.iInter fun i =>
            measurableSet_lt measurable_const (measurable_const.dist measurable_id)
        calc
          _ = ∫⁻ z, B.indicator 1 z ∂Measure.pi (fun _ : T => μ) := by
            apply lintegral_congr
            intro z
            have hz : (y, z) ∈ A ↔ z ∈ B := by simp [A, B, hy]
            by_cases h : z ∈ B
            · simp [Set.indicator_of_mem, h, hz.mpr h]
            · simp [Set.indicator_of_notMem, h, mt hz.mp h]
          _ = _ := by
            rw [lintegral_indicator_one hB]
            change Measure.pi (fun _ : T => μ) (Set.pi Set.univ (fun _ => avoidance D y)) = _
            rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard]
      · have hy' : y ∉ {y : S → Plane | (geometricGraph D y).Connected} := hy
        rw [Set.indicator_of_notMem hy']
        have hz (z : T → Plane) : (y, z) ∉ A := by simp [A, hy]
        simp only [Set.indicator_of_notMem (hz _), lintegral_zero]

end OMA.S_mo_88503

open OMA.S_mo_88503

theorem OMA.solution : type_of% @OMA.S_mo_88503.main := by
  classical
  intro N k R D hR _
  let : IsFiniteMeasure (uniformDisk R) := ⟨by
    rw [uniformDisk, Measure.smul_apply, Measure.restrict_apply_univ]
    change (volume (disk R))⁻¹ * volume (disk R) < ∞
    unfold disk
    rw [ENNReal.inv_mul_cancel
      (Metric.measure_closedBall_pos volume (0 : Plane) hR).ne'
      (measure_closedBall_lt_top (μ := volume) (x := (0 : Plane)) (r := R)).ne]
    exact ENNReal.one_lt_top⟩
  simp only [smallVertexCount]
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro S _
    have hm : Measurable ({x | isComponent D x S}.indicator
        (1 : (Fin N → Plane) → ℝ≥0∞)) :=
      measurable_const.indicator (measurable_component D S)
    exact (lintegral_const_mul (S.card : ℝ≥0∞) hm).trans
      (congrArg (fun a : ℝ≥0∞ => (S.card : ℝ≥0∞) * a)
        (component_integral D S (uniformDisk R)))
  · intro S _
    exact measurable_const.mul (measurable_const.indicator (measurable_component D S))
