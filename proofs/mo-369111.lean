import OMAStatements.S_mo_369111

open Set

namespace OMA.Mo369111

private abbrev Plane := ℝ × ℝ

private abbrev square : Set Plane := Icc 0 1 ×ˢ Icc 0 1

private def openInSquare (S : Set Plane) : Prop :=
  ∃ O : Set Plane, IsOpen O ∧ S = square ∩ O

private lemma openInSquare_union {S T : Set Plane} (hs : openInSquare S)
    (ht : openInSquare T) : openInSquare (S ∪ T) := by
  obtain ⟨O, hO, rfl⟩ := hs
  obtain ⟨P, hP, rfl⟩ := ht
  exact ⟨O ∪ P, hO.union hP, (inter_union_distrib_left square O P).symm⟩

private abbrev lower (l r h : ℝ) : Set Plane := Ioo l r ×ˢ Ico 0 h
private abbrev upper (l r : ℝ) : Set Plane := Ioo l r ×ˢ Ioo (1 / 2) 1

private lemma openInSquare_lower {l r h : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hh : h ≤ 1) :
    openInSquare (lower l r h) := by
  refine ⟨Ioo l r ×ˢ Iio h, isOpen_Ioo.prod isOpen_Iio, ?_⟩
  ext p
  simp only [lower, mem_inter_iff, mem_prod, mem_Ioo, mem_Ico, mem_Icc, mem_Iio]
  constructor
  · rintro ⟨⟨hxl, hxr⟩, hy0, hyh⟩
    exact ⟨⟨⟨hl.trans hxl.le, hxr.le.trans hr⟩, hy0, hyh.le.trans hh⟩,
      ⟨hxl, hxr⟩, hyh⟩
  · rintro ⟨⟨_, hy0, _⟩, hx, hyh⟩
    exact ⟨hx, hy0, hyh⟩

private lemma openInSquare_upper {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) :
    openInSquare (upper l r) := by
  refine ⟨upper l r, isOpen_Ioo.prod isOpen_Ioo, ?_⟩
  apply (inter_eq_right.mpr ?_).symm
  rintro p ⟨⟨hxl, hxr⟩, hyh, hy1⟩
  exact ⟨⟨hl.trans hxl.le, hxr.le.trans hr⟩, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hyh.le,
    hy1.le⟩

private lemma openInSquare_subset {S : Set Plane} (h : openInSquare S) : S ⊆ square := by
  obtain ⟨O, _, rfl⟩ := h
  exact inter_subset_left

private lemma frontier_iff_bottom {p : Plane} (hpQ : p ∈ square) (hx : p.1 ∈ Ioo (0 : ℝ) 1)
    (hy : p.2 < 1) : p ∈ frontier square ↔ p.2 = 0 := by
  rw [square, frontier, (isClosed_Icc.prod isClosed_Icc).closure_eq, interior_prod_eq, interior_Icc]
  constructor
  · intro hp
    by_contra hne
    exact hp.2 ⟨hx, lt_of_le_of_ne hpQ.2.1 (fun h => hne h.symm), hy⟩
  · intro h
    exact ⟨hpQ, fun hi => (ne_of_gt hi.2.1) h⟩

private noncomputable abbrev a : Plane := (1 / 4, 0)
private noncomputable abbrev b : Plane := (3 / 4, 0)
private noncomputable abbrev m : Plane := (1 / 2, 0)

private abbrev bottom : Set Plane := lower 0 1 (1 / 2)
private abbrev topStrip : Set Plane := upper 0 1
private abbrev leftStrip : Set Plane := lower 0 (1 / 3) 1
private abbrev rightStrip : Set Plane := lower (2 / 3) 1 1

private abbrev bypass : Set Plane := (leftStrip ∪ topStrip) ∪ rightStrip
private abbrev region : Set Plane := bottom ∪ bypass

private abbrev lowerBarrier : Set Plane := lower (1 / 3) (2 / 3) (1 / 2)
private abbrev upperBarrier : Set Plane := upper (1 / 3) (2 / 3)
private abbrev barrier : Set Plane := lowerBarrier ∪ upperBarrier

private lemma region_open : openInSquare region :=
  openInSquare_union (openInSquare_lower le_rfl le_rfl (by norm_num))
    (openInSquare_union
      (openInSquare_union (openInSquare_lower le_rfl (by norm_num) le_rfl)
        (openInSquare_upper le_rfl le_rfl))
      (openInSquare_lower (by norm_num) le_rfl le_rfl))

private lemma barrier_open : openInSquare barrier :=
  openInSquare_union (openInSquare_lower (by norm_num) (by norm_num) (by norm_num))
    (openInSquare_upper (by norm_num) (by norm_num))

private lemma barrier_subset : barrier ⊆ region := by
  have hx : Ioo (1 / 3 : ℝ) (2 / 3) ⊆ Ioo 0 1 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  rintro p (hp | hp)
  · exact Or.inl (prod_mono hx Subset.rfl hp)
  · exact Or.inr (Or.inl (Or.inr (prod_mono hx Subset.rfl hp)))

private lemma bypass_connected : IsConnected bypass := by
  have hL : IsConnected leftStrip :=
    (isConnected_Ioo (by norm_num)).prod (isConnected_Ico (by norm_num))
  have hT : IsConnected topStrip :=
    (isConnected_Ioo (by norm_num)).prod (isConnected_Ioo (by norm_num))
  have hR : IsConnected rightStrip :=
    (isConnected_Ioo (by norm_num)).prod (isConnected_Ico (by norm_num))
  have hp : ((1 / 4, 3 / 4) : Plane) ∈ leftStrip ∩ topStrip := by
    norm_num [leftStrip, topStrip, lower, upper]
  have hq : ((3 / 4, 3 / 4) : Plane) ∈ topStrip ∩ rightStrip := by
    norm_num [topStrip, rightStrip, lower, upper]
  exact (hL.union ⟨_, hp⟩ hT).union ⟨_, Or.inr hq.1, hq.2⟩ hR

private lemma region_connected : IsConnected region := by
  have hB : IsConnected bottom :=
    (isConnected_Ioo (by norm_num)).prod (isConnected_Ico (by norm_num))
  have ha : a ∈ bottom ∩ leftStrip := by norm_num [a, bottom, leftStrip, lower]
  exact hB.union ⟨a, ha.1, Or.inl (Or.inl ha.2)⟩ bypass_connected

private lemma region_bounds {p : Plane} (hp : p ∈ region) : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 < 1 := by
  rcases hp with hp | ((hp | hp) | hp)
  · exact ⟨hp.1, hp.2.2.trans (by norm_num)⟩
  · exact ⟨Ioo_subset_Ioo le_rfl (by norm_num) hp.1, hp.2.2⟩
  · exact ⟨hp.1, hp.2.2⟩
  · exact ⟨Ioo_subset_Ioo (by norm_num) le_rfl hp.1, hp.2.2⟩

private lemma region_frontier : region ∩ frontier square = Ioo (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
  ext p
  constructor
  · rintro ⟨hp, hf⟩
    obtain ⟨hx, hy⟩ := region_bounds hp
    exact ⟨hx, (frontier_iff_bottom (openInSquare_subset region_open hp) hx hy).mp hf⟩
  · rintro ⟨hx, hy⟩
    change p.2 = 0 at hy
    have hp : p ∈ region :=
      Or.inl ⟨hx, by rw [mem_Ico, hy]; norm_num⟩
    exact ⟨hp, (frontier_iff_bottom (openInSquare_subset region_open hp) hx
      (region_bounds hp).2).mpr hy⟩

private lemma barrier_frontier :
    barrier ∩ frontier square = Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ ({0} : Set ℝ) := by
  ext p
  constructor
  · rintro ⟨hp, hf⟩
    obtain ⟨hx, hy⟩ := region_bounds (barrier_subset hp)
    exact ⟨hp.elim (fun h => h.1) (fun h => h.1),
      (frontier_iff_bottom (openInSquare_subset barrier_open hp) hx hy).mp hf⟩
  · rintro ⟨hx, hy⟩
    change p.2 = 0 at hy
    have hp : p ∈ barrier :=
      Or.inl ⟨hx, by rw [mem_Ico, hy]; norm_num⟩
    obtain ⟨hx', hy'⟩ := region_bounds (barrier_subset hp)
    exact ⟨hp, (frontier_iff_bottom (openInSquare_subset barrier_open hp) hx' hy').mpr hy⟩

-- The slit lies at height 1/2, so every point of the region on the center line
-- belongs to one of the two rectangles of the barrier.
private lemma center_in_barrier {p : Plane} (hp : p ∈ region) (hx : p.1 = 1 / 2) :
    p ∈ barrier := by
  have hc : p.1 ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by rw [hx]; norm_num
  rcases hp with hp | ((hp | hp) | hp)
  · exact Or.inl ⟨hc, hp.2⟩
  · have hl := hp.1.2
    rw [hx] at hl
    norm_num at hl
  · exact Or.inr ⟨hc, hp.2⟩
  · have hr := hp.1.1
    rw [hx] at hr
    norm_num at hr

private lemma barrier_separates : b ∉ connectedComponentIn (region \ barrier) a := by
  intro hb
  have ha : a ∈ region \ barrier := by
    refine ⟨Or.inl ?_, ?_⟩
    · norm_num [a, bottom, lower]
    · norm_num [a, barrier, lowerBarrier, upperBarrier, lower, upper]
  obtain ⟨p, hp, hx⟩ :=
    isPreconnected_connectedComponentIn.intermediate_value (mem_connectedComponentIn ha) hb
      continuous_fst.continuousOn (show (1 / 2 : ℝ) ∈ Icc a.1 b.1 by norm_num [a, b])
  have hp' := connectedComponentIn_subset _ _ hp
  exact hp'.2 (center_in_barrier hp'.1 hx)

private lemma midpoint_component_subset : connectedComponentIn barrier m ⊆ lowerBarrier := by
  have hm : m ∈ barrier := Or.inl (by norm_num [m, lowerBarrier, lower])
  intro p hp
  rcases connectedComponentIn_subset _ _ hp with hl | hu
  · exact hl
  · obtain ⟨q, hq, hy⟩ :=
      isPreconnected_connectedComponentIn.intermediate_value (mem_connectedComponentIn hm) hp
        continuous_snd.continuousOn
        (show (1 / 2 : ℝ) ∈ Icc m.2 p.2 from ⟨by norm_num [m], hu.2.1.le⟩)
    rcases connectedComponentIn_subset _ _ hq with hl | hu
    · exact (ne_of_lt hl.2.2 hy).elim
    · exact (ne_of_gt hu.2.1 hy).elim

-- The side strips meet the upper strip, giving a connected route over the lower barrier.
private lemma midpoint_component_does_not_separate :
    b ∈ connectedComponentIn (region \ connectedComponentIn barrier m) a := by
  have ha : a ∈ bypass := Or.inl (Or.inl (by norm_num [a, leftStrip, lower]))
  have hb : b ∈ bypass := Or.inr (by norm_num [b, rightStrip, lower])
  refine bypass_connected.2.subset_connectedComponentIn ha (fun p hp => ?_) hb
  refine ⟨Or.inr hp, fun h => ?_⟩
  have hl := midpoint_component_subset h
  rcases hp with (hs | hs) | hs
  · exact (not_lt_of_ge hs.1.2.le) hl.1.1
  · exact (not_lt_of_ge hs.2.1.le) hl.2.2
  · exact (not_lt_of_ge hl.1.2.le) hs.1.1

end OMA.Mo369111

open OMA.Mo369111 in
theorem OMA.solution : type_of% @OMA.S_mo_369111.main := by
  dsimp only
  intro h
  exact h region barrier region_open region_connected region_frontier barrier_subset
    barrier_open barrier_frontier barrier_separates midpoint_component_does_not_separate
