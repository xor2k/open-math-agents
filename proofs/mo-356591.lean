import OMAStatements.S_mo_356591

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Mo356591

variable {M : Type*} [MetricSpace M]

private def closed (p : M × ℝ) : Set M := closedBall p.1 p.2

private def triple (p : M × ℝ) : Set M := closedBall p.1 (3 * p.2)

private def covered (t : Set (M × ℝ)) : Set M := ⋃ p ∈ t, closed p

private theorem covered_mono {s t : Set (M × ℝ)} (h : s ⊆ t) : covered s ⊆ covered t := by
  intro x hx
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨p, h hp, hx⟩

private theorem covered_union (s t : Set (M × ℝ)) :
    covered (s ∪ t) = covered s ∪ covered t :=
  biUnion_union s t closed

private theorem covered_closed {t : Set (M × ℝ)} (ht : t.Finite) : IsClosed (covered t) :=
  ht.isClosed_biUnion fun _ _ => isClosed_closedBall

/-- Greedy selection from a finite family by taking a ball of largest radius. -/
private theorem finite_greedy (s : Finset (M × ℝ)) :
    (∀ p ∈ s, 0 < p.2) →
    ∃ t ⊆ s, (↑t : Set (M × ℝ)).PairwiseDisjoint closed ∧
      ∀ p ∈ s, ∃ q ∈ t, closed p ⊆ triple q := by
  classical
  refine Finset.strongInductionOn s ?_
  clear s
  intro s ih hpos
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s Prod.snd hs
  let s' := s.filter fun p => Disjoint (closed a) (closed p)
  have hsub : s' ⊆ s := Finset.filter_subset _ _
  have hnot : ¬ Disjoint (closed a) (closed a) :=
    fun h => (Set.disjoint_left.mp h) (mem_closedBall_self (hpos a ha).le)
      (mem_closedBall_self (hpos a ha).le)
  have hlt : s' ⊂ s := Finset.filter_ssubset.mpr ⟨a, ha, hnot⟩
  obtain ⟨t, hts, hd, hcover⟩ := ih s' hlt fun p hp => hpos p (hsub hp)
  refine ⟨insert a t, Finset.insert_subset_iff.mpr ⟨ha, hts.trans hsub⟩, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact hd.insert fun p hp _ => (Finset.mem_filter.mp (hts hp)).2
  · intro p hp
    by_cases h : Disjoint (closed a) (closed p)
    · obtain ⟨q, hq, hpq⟩ := hcover p (Finset.mem_filter.mpr ⟨hp, h⟩)
      exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
    · have hinter : (closed p ∩ closed a).Nonempty :=
        not_disjoint_iff_nonempty_inter.mp fun h' => h h'.symm
      have hdist : dist p.1 a.1 ≤ p.2 + a.2 :=
        dist_le_add_of_nonempty_closedBall_inter_closedBall hinter
      refine ⟨a, Finset.mem_insert_self _ _, closedBall_subset_closedBall' ?_⟩
      have hpa : p.2 ≤ a.2 := hmax p hp
      linarith

variable [MeasurableSpace M]

private structure GoodBall (μ : Measure M) (C : NNReal) (p : M × ℝ) : Prop where
  pos : 0 < p.2
  compact : IsCompact (closed p)
  ratio : μ (triple p) ≤ (C : ℝ≥0∞) * μ (closed p)

private structure Packing (μ : Measure M) (C : NNReal) (U : Set M) (t : Set (M × ℝ)) : Prop where
  finite : t.Finite
  disjoint : t.PairwiseDisjoint closed
  good : ∀ p ∈ t, GoodBall μ C p
  inside : covered t ⊆ U

private theorem empty_packing (μ : Measure M) (C : NNReal) (U : Set M) :
    Packing μ C U (∅ : Set (M × ℝ)) :=
  ⟨finite_empty, pairwiseDisjoint_empty, by simp, by simp [covered]⟩

private theorem Packing.extend {μ : Measure M} {C : NNReal} {U V : Set M} {s t : Set (M × ℝ)}
    (hs : Packing μ C U s) (ht : Packing μ C (V \ covered s) t) (hVU : V ⊆ U) :
    Packing μ C U (s ∪ t) := by
  refine ⟨hs.finite.union ht.finite, hs.disjoint.union ht.disjoint ?_, ?_, ?_⟩
  · intro p hp q hq _
    refine Set.disjoint_left.mpr fun x hxp hxq => ?_
    have hxt : x ∈ covered t := mem_iUnion₂.mpr ⟨q, hq, hxq⟩
    exact (ht.inside hxt).2 (mem_iUnion₂.mpr ⟨p, hp, hxp⟩)
  · rintro p (hp | hp)
    · exact hs.good p hp
    · exact ht.good p hp
  · rw [covered_union]
    exact union_subset hs.inside (ht.inside.trans (sdiff_subset.trans hVU))

variable [LocallyCompactSpace M]

private theorem exists_good_ball {μ : Measure M} {C : NNReal}
    (h : ∀ x : M, ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      μ (closedBall x (3 * r)) ≤ (C : ℝ≥0∞) * μ (closedBall x r))
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ p : M × ℝ, GoodBall μ C p ∧ closed p ⊆ U ∧ x ∈ ball p.1 p.2 := by
  have he : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      IsCompact (closedBall x r) ∧ closedBall x r ⊆ U := by
    exact eventually_nhdsWithin_of_eventually_nhds
      ((eventually_isCompact_closedBall x).and (eventually_closedBall_subset (hU.mem_nhds hx)))
  have hp : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hpos, hc, hsub⟩ := ((h x).and_eventually (hp.and he)).exists
  exact ⟨(x, r), ⟨hpos, hc, hr⟩, hsub, mem_ball_self hpos⟩

variable [BorelSpace M]

private theorem pack_compact {μ : Measure M} {C : NNReal}
    (h : ∀ x : M, ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      μ (closedBall x (3 * r)) ≤ (C : ℝ≥0∞) * μ (closedBall x r))
    {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ t : Set (M × ℝ), Packing μ C U t ∧ μ K ≤ (C : ℝ≥0∞) * μ (covered t) := by
  classical
  let candidates : Set (M × ℝ) := {p | GoodBall μ C p ∧ closed p ⊆ U}
  have hcover : K ⊆ ⋃ p ∈ candidates, ball p.1 p.2 := by
    intro x hx
    obtain ⟨p, hp, hsub, hxp⟩ := exists_good_ball h hU (hKU hx)
    exact mem_iUnion₂.mpr ⟨p, ⟨hp, hsub⟩, hxp⟩
  obtain ⟨s, hs, hsf, hKs⟩ := hK.elim_finite_subcover_image (fun _ _ => isOpen_ball) hcover
  have hspos : ∀ p ∈ hsf.toFinset, 0 < p.2 := fun p hp =>
    (hs (hsf.mem_toFinset.mp hp)).1.pos
  obtain ⟨t, ht, htd, hst⟩ := finite_greedy hsf.toFinset hspos
  have htgood (p : M × ℝ) (hp : p ∈ t) : GoodBall μ C p ∧ closed p ⊆ U :=
    hs (hsf.mem_toFinset.mp (ht hp))
  have htriple : K ⊆ ⋃ p ∈ t, triple p := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hKs hx)
    obtain ⟨q, hq, hpq⟩ := hst p (hsf.mem_toFinset.mpr hp)
    exact mem_iUnion₂.mpr ⟨q, hq, hpq (ball_subset_closedBall hxp)⟩
  refine ⟨↑t, ⟨t.finite_toSet, htd, fun p hp => (htgood p hp).1, ?_⟩, ?_⟩
  · exact iUnion₂_subset fun p hp => (htgood p hp).2
  · calc
      μ K ≤ μ (⋃ p ∈ t, triple p) := measure_mono htriple
      _ ≤ ∑ p ∈ t, μ (triple p) := measure_biUnion_finset_le t triple
      _ ≤ ∑ p ∈ t, (C : ℝ≥0∞) * μ (closed p) :=
        Finset.sum_le_sum fun p hp => (htgood p hp).1.ratio
      _ = (C : ℝ≥0∞) * μ (covered ↑t) := by
        rw [covered, Finset.set_biUnion_coe, measure_biUnion_finset htd
          (fun _ _ => isClosed_closedBall.measurableSet), Finset.mul_sum]

variable [SecondCountableTopology M]

/-- In a finite-measure open set, the infimum of the measures missed by finite packings is zero. -/
private theorem pack_open {μ : Measure M} [IsLocallyFiniteMeasure μ] {C : NNReal}
    (h : ∀ x : M, ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      μ (closedBall x (3 * r)) ≤ (C : ℝ≥0∞) * μ (closedBall x r))
    {U : Set M} (hU : IsOpen U) (hμU : μ U < ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t : Set (M × ℝ), Packing μ C U t ∧ μ (U \ covered t) < ε := by
  let P := {t : Set (M × ℝ) // Packing μ C U t}
  let missed (p : P) := μ (U \ covered p.1)
  let m := ⨅ p, missed p
  have hmfin : m ≠ ∞ :=
    ((iInf_le missed ⟨∅, empty_packing μ C U⟩).trans
      (measure_mono sdiff_subset)).trans_lt hμU |>.ne
  have hmzero : m = 0 := by
    by_contra hm0
    let d : ℝ≥0∞ := (C : ℝ≥0∞) + 1
    have hd0 : d ≠ 0 := by positivity
    have hdtop : d ≠ ∞ := by simp [d]
    let δ := (m / 2) / d
    have hδ : δ ≠ 0 :=
      (ENNReal.div_pos (ENNReal.div_pos hm0 (by simp)).ne' hdtop).ne'
    obtain ⟨s, hs⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right hmfin hδ)
    let V := U \ covered s.1
    have hV : IsOpen V := hU.sdiff (covered_closed s.2.finite)
    have hhalf : m / 2 < μ V :=
      (ENNReal.half_lt_self hm0 hmfin).trans_le (iInf_le missed s)
    obtain ⟨K, hKV, hK, hKμ⟩ := hV.exists_lt_isCompact hhalf
    obtain ⟨t, ht, hgain⟩ := pack_compact h hV hK hKV
    have hδle : δ ≤ μ (covered t) := by
      apply (ENNReal.div_le_iff hd0 hdtop).mpr
      calc
        m / 2 ≤ (C : ℝ≥0∞) * μ (covered t) := hKμ.le.trans hgain
        _ ≤ μ (covered t) * d := by
          rw [mul_comm (μ (covered t)), show d = (C : ℝ≥0∞) + 1 from rfl, add_mul, one_mul]
          simp
    have hst := s.2.extend ht (Subset.rfl : U ⊆ U)
    have hmissed : m ≤ μ (V \ covered t) := by
      rw [show V = U \ covered s.1 from rfl, sdiff_sdiff, ← covered_union]
      exact iInf_le missed ⟨s.1 ∪ t, hst⟩
    have hsum : μ (covered t) + μ (V \ covered t) = μ V := by
      rw [← measure_union disjoint_sdiff_right
        (hV.sdiff (covered_closed ht.finite)).measurableSet, union_sdiff_cancel ht.inside]
    have hbound : m + δ ≤ μ V := by
      rw [← hsum, add_comm (μ (covered t))]
      exact add_le_add hmissed hδle
    exact (not_lt_of_ge hbound) hs
  obtain ⟨s, hs⟩ := iInf_lt_iff.mp (show m < ε from hmzero.symm ▸ hε)
  exact ⟨s.1, s.2, hs⟩

private theorem pack_space (μ : Measure M) [IsLocallyFiniteMeasure μ] (C : NNReal)
    (h : ∀ x : M, ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      μ (closedBall x (3 * r)) ≤ (C : ℝ≥0∞) * μ (closedBall x r)) :
    ∃ t : Set (M × ℝ), t.Countable ∧
      (∀ p ∈ t, 0 < p.2 ∧ IsCompact (closed p)) ∧
      t.PairwiseDisjoint closed ∧ μ (univ \ covered t) = 0 := by
  let K := CompactExhaustion.choice M
  let U (n : ℕ) := interior (K n)
  let P := {t : Set (M × ℝ) // Packing μ C univ t}
  have extend (n : ℕ) (s : P) :
      ∃ t : P, s.1 ⊆ t.1 ∧ μ (U n \ covered t.1) < (↑(n + 1) : ℝ≥0∞)⁻¹ := by
    have hV : IsOpen (U n \ covered s.1) :=
      isOpen_interior.sdiff (covered_closed s.2.finite)
    have hμV : μ (U n \ covered s.1) < ∞ :=
      (measure_mono (sdiff_subset.trans interior_subset)).trans_lt (K.isCompact n).measure_lt_top
    have hε : 0 < (↑(n + 1) : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by simp)
    obtain ⟨t, ht, hres⟩ := pack_open h hV hμV hε
    refine ⟨⟨s.1 ∪ t, s.2.extend ht (subset_univ _)⟩, subset_union_left, ?_⟩
    rw [covered_union, ← sdiff_sdiff]
    exact hres
  choose next hnext using extend
  let seq : ℕ → P := Nat.rec ⟨∅, empty_packing μ C univ⟩ next
  have hseq (n : ℕ) : (seq n).1 ⊆ (seq (n + 1)).1 ∧
      μ (U n \ covered (seq (n + 1)).1) < (↑(n + 1) : ℝ≥0∞)⁻¹ := hnext n (seq n)
  have hmono : Monotone (fun n => (seq n).1) :=
    monotone_nat_of_le_succ fun n => (hseq n).1
  let T := ⋃ n, (seq n).1
  have hT (n : ℕ) : (seq n).1 ⊆ T := subset_iUnion (fun i => (seq i).1) n
  refine ⟨T, countable_iUnion fun n => (seq n).2.finite.countable, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    have hgood := (seq n).2.good p hn
    exact ⟨hgood.pos, hgood.compact⟩
  · intro p hp q hq hpq
    obtain ⟨m, hm⟩ := mem_iUnion.mp hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hq
    exact (seq (max m n)).2.disjoint
      (hmono (le_max_left m n) hm) (hmono (le_max_right m n) hn) hpq
  · have hUcover : ⋃ n, U n = univ := iUnion_eq_univ_iff.mpr fun x => by
      obtain ⟨n, hn⟩ := K.exists_mem x
      exact ⟨n + 1, K.subset_interior_succ n hn⟩
    rw [← hUcover, iUnion_sdiff]
    refine measure_iUnion_null_iff.mpr fun n => nonpos_iff_eq_zero.mp ?_
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    let l := max n k
    have hn : U n ⊆ U l := interior_mono (K.subset (le_max_left n k))
    have hk' : k ≤ l + 1 := (le_max_right n k).trans (Nat.le_succ l)
    calc
      μ (U n \ covered T) ≤ μ (U l \ covered (seq (l + 1)).1) :=
        measure_mono (sdiff_subset_sdiff hn (covered_mono (hT (l + 1))))
      _ ≤ (↑(l + 1) : ℝ≥0∞)⁻¹ := (hseq l).2.le
      _ ≤ (↑k : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (by exact_mod_cast hk')
      _ ≤ ε := hk.le

end Mo356591

theorem OMA.solution : type_of% @OMA.S_mo_356591.main := by
  intro M _ _ _ _ _ μ _ C h
  exact Mo356591.pack_space μ C h
