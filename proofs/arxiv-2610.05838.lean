import OMAStatements.S_arxiv_2610_05838

namespace OMA.AxisParallelSegments

private abbrev Point := ℝ × ℝ

private def coord (p : Point) : Bool → ℝ
  | true => p.1
  | false => p.2

private theorem eq_of_coords {p q : Point} (h : ∀ d, coord p d = coord q d) : p = q :=
  Prod.ext (h true) (h false)

private def lower (a b : Point) (d : Bool) : ℝ := min (coord a d) (coord b d)

private def upper (a b : Point) (d : Bool) : ℝ := max (coord a d) (coord b d)

private def AxisParallel (a b : Point) : Prop :=
  a.1 = b.1 ∨ a.2 = b.2

private theorem axis_iff_frozen {a b : Point} :
    AxisParallel a b ↔ ∃ d : Bool, coord a (!d) = coord b (!d) := by
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨d, h⟩
    cases d
    · exact Or.inl h
    · exact Or.inr h

private def InBounds (a b p : Point) : Prop :=
  ∀ d, lower a b d ≤ coord p d ∧ coord p d ≤ upper a b d

/-- An axis-parallel segment fills the product of its coordinate intervals. -/
private theorem mem_segment_iff_bounds {a b p : Point} (ha : AxisParallel a b) :
    p ∈ segment ℝ a b ↔ InBounds a b p := by
  constructor
  · intro hp d
    have h := Prod.segment_subset (𝕜 := ℝ) a b hp
    cases d
    · have hy := h.2
      rw [segment_eq_Icc'] at hy
      exact hy
    · have hx := h.1
      rw [segment_eq_Icc'] at hx
      exact hx
  · intro hp
    rcases a with ⟨ax, ay⟩
    rcases b with ⟨bx, by'⟩
    rcases p with ⟨px, py⟩
    rcases ha with hx | hy
    · change ax = bx at hx
      subst bx
      have h := hp true
      change min ax ax ≤ px ∧ px ≤ max ax ax at h
      rw [min_self, max_self] at h
      obtain rfl : px = ax := le_antisymm h.2 h.1
      rw [← Prod.image_mk_segment_right]
      exact ⟨py, by rw [segment_eq_Icc']; exact hp false, rfl⟩
    · change ay = by' at hy
      subst by'
      have h := hp false
      change min ay ay ≤ py ∧ py ≤ max ay ay at h
      rw [min_self, max_self] at h
      obtain rfl : py = ay := le_antisymm h.2 h.1
      rw [← Prod.image_mk_segment_left]
      exact ⟨px, by rw [segment_eq_Icc']; exact hp true, rfl⟩

private theorem frozen_coord {a b p : Point} {d : Bool} (hp : InBounds a b p)
    (h : coord a d = coord b d) : coord p d = coord a d := by
  have hb := hp d
  rw [lower, upper, ← h, min_self, max_self] at hb
  exact le_antisymm hb.2 hb.1

/-- In each coordinate, the largest lower bound belongs to all the intervals. -/
private theorem common_point {ι : Type*} [Finite ι] [Nonempty ι]
    {a b : ι → Point} (ha : ∀ i, AxisParallel (a i) (b i))
    (ht : ∀ i j, i ≠ j →
      (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Nonempty) :
    ∃ p : Point, ∀ i, p ∈ segment ℝ (a i) (b i) := by
  classical
  have hcoord (d : Bool) : ∃ t : ℝ, ∀ i, lower (a i) (b i) d ≤ t ∧
      t ≤ upper (a i) (b i) d := by
    obtain ⟨k, hk⟩ := Finite.exists_max fun i => lower (a i) (b i) d
    refine ⟨lower (a k) (b k) d, fun i => ⟨hk i, ?_⟩⟩
    by_cases h : k = i
    · subst k
      exact min_le_max
    · obtain ⟨q, hqk, hqi⟩ := ht k i h
      exact (((mem_segment_iff_bounds (ha k)).mp hqk) d).1.trans
        (((mem_segment_iff_bounds (ha i)).mp hqi) d).2
  obtain ⟨x, hx⟩ := hcoord true
  obtain ⟨y, hy⟩ := hcoord false
  refine ⟨(x, y), fun i => (mem_segment_iff_bounds (ha i)).mpr ?_⟩
  intro d
  cases d
  · exact hy i
  · exact hx i

private theorem eq_of_axis_coords {p q : Point} (d : Bool)
    (h : coord p d = coord q d) (hf : coord p (!d) = coord q (!d)) : p = q := by
  cases d
  · exact Prod.ext hf h
  · exact Prod.ext h hf

private theorem not_endpoint_iff_strict {a b p : Point} {d : Bool}
    (hf : coord a (!d) = coord b (!d)) (hp : InBounds a b p) :
    (p ≠ a ∧ p ≠ b) ↔ lower a b d < coord p d ∧ coord p d < upper a b d := by
  have ha := frozen_coord hp hf
  have ea : p = a ↔ coord p d = coord a d :=
    ⟨congrArg (fun q => coord q d), fun h => eq_of_axis_coords d h ha⟩
  have eb : p = b ↔ coord p d = coord b d :=
    ⟨congrArg (fun q => coord q d), fun h => eq_of_axis_coords d h (ha.trans hf)⟩
  rw [ne_eq, ne_eq, ea, eb]
  have h := hp d
  unfold lower upper at h ⊢
  rcases le_total (coord a d) (coord b d) with hab | hba
  · rw [min_eq_left hab, max_eq_right hab] at h ⊢
    exact ⟨fun ⟨hna, hnb⟩ => ⟨lt_of_le_of_ne h.1 (Ne.symm hna), lt_of_le_of_ne h.2 hnb⟩,
      fun ⟨hlt, hgt⟩ => ⟨hlt.ne', hgt.ne⟩⟩
  · rw [min_eq_right hba, max_eq_left hba] at h ⊢
    exact ⟨fun ⟨hna, hnb⟩ => ⟨lt_of_le_of_ne h.1 (Ne.symm hnb), lt_of_le_of_ne h.2 hna⟩,
      fun ⟨hlt, hgt⟩ => ⟨hgt.ne, hlt.ne'⟩⟩

private def changeCoord (p : Point) (d : Bool) (t : ℝ) : Point :=
  if d then (t, p.2) else (p.1, t)

private theorem openSegment_changeCoord {p a b : Point} {d : Bool} {t : ℝ}
    (hp : InBounds a b p) (hf : coord a (!d) = coord b (!d))
    (ht : lower a b d < t ∧ t < upper a b d) :
    changeCoord p d t ∈ openSegment ℝ a b := by
  have hsame : coord (changeCoord p d t) d = t := by cases d <;> rfl
  have hother : coord (changeCoord p d t) (!d) = coord p (!d) := by cases d <;> rfl
  have hbounds : InBounds a b (changeCoord p d t) := by
    intro c
    rcases Bool.eq_or_eq_not c d with h | h
    · rw [h, hsame]
      exact ⟨ht.1.le, ht.2.le⟩
    · rw [h, hother]
      exact hp (!d)
  have hne := (not_endpoint_iff_strict hf hbounds).mpr (by rwa [hsame])
  exact mem_openSegment_of_ne_left_right hne.1.symm hne.2.symm
    ((mem_segment_iff_bounds (axis_iff_frozen.mpr ⟨d, hf⟩)).mpr hbounds)

/-- A direction records the varying coordinate and whether it increases or decreases. -/
private def ExtendsIn (p a b : Point) (dir : Bool × Bool) : Prop :=
  coord a (!dir.1) = coord b (!dir.1) ∧
    if dir.2 then coord p dir.1 < upper a b dir.1 else lower a b dir.1 < coord p dir.1

/-- Two segments extending from the same point in the same direction overlap in their interiors. -/
private theorem not_shared_direction {p a b c e : Point} {dir : Bool × Bool}
    (hp : InBounds a b p) (hq : InBounds c e p)
    (hd : Disjoint (openSegment ℝ a b) (openSegment ℝ c e))
    (ha : ExtendsIn p a b dir) (hc : ExtendsIn p c e dir) : False := by
  rcases dir with ⟨d, s⟩
  cases s
  · obtain ⟨t, hlt, htp⟩ := exists_between (max_lt ha.2 hc.2)
    exact Set.disjoint_left.mp hd
      (openSegment_changeCoord hp ha.1
        ⟨(le_max_left _ _).trans_lt hlt, htp.trans_le (hp d).2⟩)
      (openSegment_changeCoord hq hc.1
        ⟨(le_max_right _ _).trans_lt hlt, htp.trans_le (hq d).2⟩)
  · obtain ⟨t, hpt, hlt⟩ := exists_between (lt_min ha.2 hc.2)
    exact Set.disjoint_left.mp hd
      (openSegment_changeCoord hp ha.1
        ⟨(hp d).1.trans_lt hpt, hlt.trans_le (min_le_left _ _)⟩)
      (openSegment_changeCoord hq hc.1
        ⟨(hq d).1.trans_lt hpt, hlt.trans_le (min_le_right _ _)⟩)

/-- Two distinct common points would give both segments the same direction. -/
private theorem pair_common_point_unique {p q a b c e : Point}
    (hab : AxisParallel a b) (hce : AxisParallel c e)
    (hd : Disjoint (openSegment ℝ a b) (openSegment ℝ c e))
    (hpa : p ∈ segment ℝ a b) (hpc : p ∈ segment ℝ c e)
    (hqa : q ∈ segment ℝ a b) (hqc : q ∈ segment ℝ c e) : p = q := by
  apply eq_of_coords
  intro d
  by_contra hne
  have hex : ∃ s : Bool, if s then coord p d < coord q d else coord q d < coord p d := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨true, hlt⟩
    · exact ⟨false, hgt⟩
  obtain ⟨s, hs⟩ := hex
  have hdir {x y : Point} (hxy : AxisParallel x y) (hp : InBounds x y p)
      (hq : InBounds x y q) : ExtendsIn p x y (d, s) := by
    obtain ⟨f, hf⟩ := axis_iff_frozen.mp hxy
    have hf' : coord x (!d) = coord y (!d) := by
      rcases Bool.eq_or_eq_not f d with h | h
      · simpa only [h] using hf
      · rw [h, Bool.not_not] at hf
        exact (hne ((frozen_coord hp hf).trans (frozen_coord hq hf).symm)).elim
    refine ⟨hf', ?_⟩
    cases s
    · exact (hq d).1.trans_lt hs
    · exact hs.trans_le (hq d).2
  have hpab := (mem_segment_iff_bounds hab).mp hpa
  have hpce := (mem_segment_iff_bounds hce).mp hpc
  exact not_shared_direction hpab hpce hd
    (hdir hab hpab ((mem_segment_iff_bounds hab).mp hqa))
    (hdir hce hpce ((mem_segment_iff_bounds hce).mp hqc))

private theorem exists_direction {a b p : Point} (ha : AxisParallel a b)
    (hne : a ≠ b) : ∃ dir, ExtendsIn p a b dir := by
  obtain ⟨d, hf⟩ := axis_iff_frozen.mp ha
  have hw : lower a b d < upper a b d :=
    min_lt_max.mpr (fun h => hne (eq_of_axis_coords d h hf))
  by_cases h : coord p d < upper a b d
  · exact ⟨(d, true), hf, h⟩
  · exact ⟨(d, false), hf, hw.trans_le (le_of_not_gt h)⟩

/-- Four segments through a point exhaust its four axis directions. -/
private theorem all_endpoints {a b : Fin 4 → Point} {p : Point}
    (hne : ∀ i, a i ≠ b i) (ha : ∀ i, AxisParallel (a i) (b i))
    (hd : ∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j)))
    (hp : ∀ i, p ∈ segment ℝ (a i) (b i)) :
    ∀ i, p = a i ∨ p = b i := by
  classical
  have hbounds (i : Fin 4) := (mem_segment_iff_bounds (ha i)).mp (hp i)
  have heq {i j : Fin 4} {dir : Bool × Bool}
      (hi : ExtendsIn p (a i) (b i) dir) (hj : ExtendsIn p (a j) (b j) dir) : i = j := by
    by_contra hij
    exact not_shared_direction (hbounds i) (hbounds j) (hd i j hij) hi hj
  have hex (i : Fin 4) : ∃ dir, ExtendsIn p (a i) (b i) dir :=
    exists_direction (ha i) (hne i)
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j h
    exact heq (hf i) (h.symm ▸ hf j)
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by simp [Fintype.card_prod, Fintype.card_bool]⟩).2
  have hchosen {i : Fin 4} {dir : Bool × Bool} (hi : ExtendsIn p (a i) (b i) dir) :
      f i = dir := by
    obtain ⟨j, hj⟩ := hsurj dir
    have hij := heq hi (hj ▸ hf j)
    exact hij ▸ hj
  intro i
  by_contra! h
  obtain ⟨d, hfixed⟩ := axis_iff_frozen.mp (ha i)
  have hstrict := (not_endpoint_iff_strict hfixed (hbounds i)).mp h
  have hneg : f i = (d, false) := hchosen ⟨hfixed, hstrict.1⟩
  have hpos : f i = (d, true) := hchosen ⟨hfixed, hstrict.2⟩
  exact Bool.false_ne_true (congrArg Prod.snd (hneg.symm.trans hpos))

end OMA.AxisParallelSegments

open OMA.AxisParallelSegments in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_05838.main := by
  constructor
  · intro a b _ ha ht hd
    obtain ⟨p, hp⟩ := common_point ha ht
    refine ⟨p, hp, fun q hq => ?_⟩
    exact pair_common_point_unique (ha 0) (ha 1) (hd 0 1 (by decide)) (hq 0) (hq 1) (hp 0) (hp 1)
  · intro a b hne ha ht hd
    obtain ⟨p, hp⟩ := common_point ha ht
    have he := all_endpoints hne ha hd hp
    refine ⟨p, fun i => ⟨hp i, he i⟩, fun q hq => ?_⟩
    exact pair_common_point_unique (ha 0) (ha 1) (hd 0 1 (by decide)) (hq 0) (hq 1) (hp 0) (hp 1)
