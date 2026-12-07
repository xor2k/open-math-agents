import OMAStatements.S_mo_18752

open Set Function Topology unitInterval
open scoped BigOperators

namespace OMA_Helpers

noncomputable section

abbrev Color := Bool × ℤ × ℤ
abbrev Point := Fin 4 → ℝ

def rootColor : Color := (false, 0, 0)

def color (l : List Color) : Color := l.headD rootColor

-- The lists record reduced walks from the root, in reverse order.
def Good : List Color → Prop
  | [] => True
  | j :: l => Good l ∧ j.1 ≠ (color l).1 ∧ (l ≠ [] → j ≠ color l.tail)

abbrev Vertex := {l : List Color // Good l}

def root : Vertex := ⟨[], trivial⟩

def label (v : Vertex) : Color := color v.1

def depth (v : Vertex) : ℕ := v.1.length

def parent (v : Vertex) : Vertex :=
  ⟨v.1.tail, by
    obtain ⟨l, hl⟩ := v
    cases l with
    | nil => trivial
    | cons j l => exact hl.1⟩

theorem depth_parent {v : Vertex} (h : v ≠ root) : depth (parent v) < depth v := by
  obtain ⟨l, hl⟩ := v
  cases l with
  | nil => exact (h (Subtype.ext rfl)).elim
  | cons j l => exact Nat.lt_succ_self _

theorem eq_root_of_depth {v : Vertex} (h : depth v = 0) : v = root :=
  Subtype.ext (List.length_eq_zero_iff.mp h)

theorem side_parent {v : Vertex} (h : v ≠ root) : (label v).1 ≠ (label (parent v)).1 := by
  obtain ⟨l, hl⟩ := v
  cases l with
  | nil => exact (h (Subtype.ext rfl)).elim
  | cons j l => exact hl.2.1

def Edge (v w : Vertex) : Prop :=
  (v ≠ root ∧ parent v = w) ∨ (w ≠ root ∧ parent w = v)

theorem Edge.symm {v w : Vertex} (h : Edge v w) : Edge w v := Or.symm h

theorem Edge.side {v w : Vertex} (h : Edge v w) : (label v).1 ≠ (label w).1 := by
  rcases h with ⟨hv, rfl⟩ | ⟨hw, rfl⟩
  · exact side_parent hv
  · exact (side_parent hw).symm

theorem edge_exists (v : Vertex) (j : Color) (hj : j.1 ≠ (label v).1) :
    ∃ w, Edge v w ∧ label w = j := by
  by_cases h : v ≠ root ∧ j = label (parent v)
  · exact ⟨parent v, Or.inl ⟨h.1, rfl⟩, h.2.symm⟩
  · have hg : Good (j :: v.1) :=
      ⟨v.2, hj, fun hn he => h ⟨fun e => hn (congrArg Subtype.val e), he⟩⟩
    exact ⟨⟨j :: v.1, hg⟩, Or.inr ⟨(by
      intro e
      have he := congrArg Subtype.val e
      cases he), Subtype.ext rfl⟩, rfl⟩

theorem child_data {v w : Vertex} (hw : w ≠ root) (he : parent w = v) :
    w.1 = label w :: v.1 ∧ (v ≠ root → label w ≠ label (parent v)) := by
  subst v
  obtain ⟨l, hl⟩ := w
  cases l with
  | nil => exact (hw (Subtype.ext rfl)).elim
  | cons j l =>
    exact ⟨rfl, fun hn => hl.2.2 (fun h => hn (Subtype.ext h))⟩

theorem edge_unique {v w u : Vertex} (hw : Edge v w) (hu : Edge v u)
    (h : label w = label u) : w = u := by
  rcases hw with ⟨hv, rfl⟩ | ⟨hw, hwp⟩
  · rcases hu with ⟨_, he⟩ | ⟨hu, hup⟩
    · exact he
    · exact False.elim ((child_data hu hup).2 hv h.symm)
  · rcases hu with ⟨hv, rfl⟩ | ⟨hu, hup⟩
    · exact False.elim ((child_data hw hwp).2 hv h)
    · apply Subtype.ext
      rw [(child_data hw hwp).1, (child_data hu hup).1, h]

theorem label_exists (j : Color) : ∃ v : Vertex, label v = j := by
  let v : Vertex := ⟨[(true, 0, 0)], by simp [Good, color, rootColor]⟩
  cases hj : j.1
  · obtain ⟨w, _, hw⟩ := edge_exists v j (by rw [hj]; decide)
    exact ⟨w, hw⟩
  · obtain ⟨w, _, hw⟩ := edge_exists root j (by rw [hj]; decide)
    exact ⟨w, hw⟩

-- A color picks one coordinate pair and one open unit square in that pair.
def idx (b : Bool) : Fin 4 := if b then 1 else 0
def jdx (b : Bool) : Fin 4 := if b then 3 else 2

def score (j : Color) (p : Point) : ℝ :=
  max 0 (min (min (p (idx j.1) - j.2.1) (j.2.1 + 1 - p (idx j.1)))
    (min (p (jdx j.1) - j.2.2) (j.2.2 + 1 - p (jdx j.1))))

def cell (j : Color) : Set Point := {p | 0 < score j p}

theorem mem_cell {j : Color} {p : Point} :
    p ∈ cell j ↔
      (↑j.2.1 < p (idx j.1) ∧ p (idx j.1) < ↑j.2.1 + 1) ∧
      (↑j.2.2 < p (jdx j.1) ∧ p (jdx j.1) < ↑j.2.2 + 1) := by
  simp [cell, score]

theorem score_nonneg (j : Color) (p : Point) : 0 ≤ score j p := le_max_left ..

theorem continuous_score (j : Color) : Continuous (score j) := by
  unfold score
  fun_prop

theorem convex_cell (j : Color) : Convex ℝ (cell j) := by
  have he : cell j =
    (fun p : Point => p (idx j.1)) ⁻¹' Ioo (↑j.2.1 : ℝ) (↑j.2.1 + 1) ∩
    (fun p : Point => p (jdx j.1)) ⁻¹' Ioo (↑j.2.2 : ℝ) (↑j.2.2 + 1) := by
    ext p
    exact mem_cell
  rw [he]
  exact ((convex_Ioo ..).linear_preimage (LinearMap.proj _)).inter
    ((convex_Ioo ..).linear_preimage (LinearMap.proj _))

theorem int_interval_unique {x : ℝ} {a b : ℤ}
    (ha : (a : ℝ) < x ∧ x < a + 1) (hb : (b : ℝ) < x ∧ x < b + 1) : a = b := by
  have ha' : ⌊x⌋ = a := Int.floor_eq_iff.mpr ⟨ha.1.le, ha.2⟩
  have hb' : ⌊x⌋ = b := Int.floor_eq_iff.mpr ⟨hb.1.le, hb.2⟩
  exact ha'.symm.trans hb'

theorem cell_unique {j k : Color} {p : Point} (hj : p ∈ cell j) (hk : p ∈ cell k)
    (h : j.1 = k.1) : j = k := by
  rw [mem_cell] at hj hk
  rw [← h] at hk
  exact Prod.ext h (Prod.ext (int_interval_unique hj.1 hk.1) (int_interval_unique hj.2 hk.2))

abbrev Z : Set ℝ := range (fun k : ℤ => (k : ℝ))

theorem exists_interval_iff (x : ℝ) :
    (∃ a : ℤ, (a : ℝ) < x ∧ x < a + 1) ↔ x ∉ Z := by
  constructor
  · rintro ⟨a, ha⟩ ⟨b, rfl⟩
    change (a : ℝ) < (b : ℝ) ∧ (b : ℝ) < (a : ℝ) + 1 at ha
    have h₁ : a < b := by exact_mod_cast ha.1
    have h₂ : b < a + 1 := by exact_mod_cast ha.2
    omega
  · intro hx
    refine ⟨⌊x⌋, lt_of_le_of_ne (Int.floor_le x) (fun h => hx ⟨_, h⟩), Int.lt_floor_add_one x⟩

def spaceSet : Set Point := {p | ∃ j, p ∈ cell j}
abbrev Space := ↥spaceSet

theorem spaceSet_eq : spaceSet =
    ({p : Point | p 2 ∈ Z ∧ p 3 ∈ Z} ∪ {p : Point | p 0 ∈ Z ∧ p 3 ∈ Z} ∪
      {p : Point | p 1 ∈ Z ∧ p 2 ∈ Z} ∪ {p : Point | p 0 ∈ Z ∧ p 1 ∈ Z})ᶜ := by
  ext p
  have side (b : Bool) : (∃ a c : ℤ, p ∈ cell (b, a, c)) ↔
      p (idx b) ∉ Z ∧ p (jdx b) ∉ Z := by
    simp only [mem_cell]
    rw [← exists_interval_iff, ← exists_interval_iff]
    constructor
    · rintro ⟨a, c, ha, hc⟩
      exact ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
      exact ⟨a, c, ha, hc⟩
  have hs : p ∈ spaceSet ↔ (∃ a c : ℤ, p ∈ cell (false, a, c)) ∨
      (∃ a c : ℤ, p ∈ cell (true, a, c)) := by
    constructor
    · rintro ⟨⟨b, a, c⟩, h⟩
      cases b
      · exact Or.inl ⟨a, c, h⟩
      · exact Or.inr ⟨a, c, h⟩
    · rintro (⟨a, c, h⟩ | ⟨a, c, h⟩) <;> exact ⟨_, h⟩
  rw [hs, side, side]
  simp only [idx, jdx, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff,
    Set.mem_union, Set.mem_ofPred_eq]
  tauto

def mid : Point := fun _ => 1 / 2

def center (j : Color) : Point := fun i =>
  if i = idx j.1 then (j.2.1 : ℝ) + 1 / 2 else
  if i = jdx j.1 then (j.2.2 : ℝ) + 1 / 2 else mid i

theorem idx_ne_jdx (b : Bool) : idx b ≠ jdx b := by cases b <;> decide

theorem center_mem (j : Color) : center j ∈ cell j := by
  rw [mem_cell]
  simp [center, Ne.symm (idx_ne_jdx _)]; norm_num

theorem center_other {j k : Color} (h : j.1 ≠ k.1) :
    center k (idx j.1) = mid (idx j.1) ∧ center k (jdx j.1) = mid (jdx j.1) := by
  have ha : idx j.1 ≠ idx k.1 ∧ idx j.1 ≠ jdx k.1 ∧
      jdx j.1 ≠ idx k.1 ∧ jdx j.1 ≠ jdx k.1 := by
    cases hj : j.1 <;> cases hk : k.1 <;> simp_all <;> decide
  simp [center, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]

theorem mid_mem (b : Bool) : mid ∈ cell (b, 0, 0) := by
  rw [mem_cell]
  norm_num [mid]

theorem space_pathConnected : PathConnectedSpace Space := by
  let m : Space := ⟨mid, ⟨_, mid_mem false⟩⟩
  refine ⟨⟨m⟩, fun x y => ?_⟩
  have join (p q : Space) (j : Color) (hp : p.1 ∈ cell j) (hq : q.1 ∈ cell j) :
      Joined p q := by
    have H (t : I) : (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1 ∈ cell j :=
      convex_cell j hp hq (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
    exact ⟨⟨⟨fun t => ⟨_, ⟨j, H t⟩⟩, by
      apply Continuous.subtype_mk
      fun_prop⟩, by apply Subtype.ext; simp, by apply Subtype.ext; simp⟩⟩
  have step (p : Space) : Joined p m := by
    obtain ⟨j, hj⟩ := p.2
    let q : Space := ⟨center j, ⟨j, center_mem j⟩⟩
    refine (join p q j hj (center_mem j)).trans (join q m (!j.1, 0, 0) ?_ (mid_mem _))
    have h : (!j.1) ≠ j.1 := by cases j.1 <;> decide
    have hc := center_other (j := (!j.1, 0, 0)) (k := j) h
    rw [mem_cell] at *
    simpa [q, hc.1, hc.2, mid] using (show (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 0 + 1 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 0 + 1 by norm_num)
  exact (step x).trans (step y).symm

def weights (p : Space) (v : Vertex) (w : Vertex) : ℝ := by
  classical
  exact if w = v ∨ Edge v w then score (label w) p.1 else 0

theorem weights_nonneg (p : Space) (v w : Vertex) : 0 ≤ weights p v w := by
  classical
  unfold weights
  split_ifs
  · exact score_nonneg ..
  · rfl

theorem weights_pos {p : Space} {v w : Vertex} :
    0 < weights p v w ↔ (w = v ∨ Edge v w) ∧ p.1 ∈ cell (label w) := by
  classical
  by_cases h : w = v ∨ Edge v w <;> simp [weights, h, cell]

theorem weights_at_most_one {p : Space} {v w u : Vertex}
    (hw : 0 < weights p v w) (hu : 0 < weights p v u)
    (h : (label w).1 = (label u).1) : w = u := by
  obtain ⟨hw, hwp⟩ := weights_pos.mp hw
  obtain ⟨hu, hup⟩ := weights_pos.mp hu
  rcases hw with rfl | hw <;> rcases hu with rfl | hu
  · rfl
  · exact (hu.side h).elim
  · exact (hw.side h.symm).elim
  · exact edge_unique hw hu (cell_unique hwp hup h)

theorem weights_exists {p : Space} {v : Vertex} (hv : p.1 ∈ cell (label v))
    {j : Color} (hj : p.1 ∈ cell j) : ∃ w, label w = j ∧ 0 < weights p v w := by
  by_cases h : j.1 = (label v).1
  · exact ⟨v, cell_unique hv hj h.symm, weights_pos.mpr ⟨Or.inl rfl, hv⟩⟩
  · obtain ⟨w, hw, hwe⟩ := edge_exists v j h
    exact ⟨w, hwe, weights_pos.mpr ⟨Or.inr hw, hwe ▸ hj⟩⟩

theorem weights_change {p : Space} {v w : Vertex} (hv : p.1 ∈ cell (label v))
    (hw : 0 < weights p v w) : weights p v = weights p w := by
  classical
  have hwp := (weights_pos.mp hw).2
  rcases (weights_pos.mp hw).1 with rfl | he
  · rfl
  funext u
  by_cases hu : p.1 ∈ cell (label u)
  · by_cases hs : (label u).1 = (label v).1
    · have hlabel := cell_unique hu hv hs
      by_cases huv : u = v
      · subst u
        simp [weights, he.symm]
      · have hn₁ : ¬ Edge v u := fun h => h.side hs.symm
        have hn₂ : ¬ Edge w u := fun h => huv (edge_unique h he.symm hlabel)
        have hn₃ : u ≠ w := fun h => he.side (h ▸ hs).symm
        simp [weights, huv, hn₁, hn₂, hn₃]
    · have hs' : (label u).1 = (label w).1 := by
        have hh := he.side
        cases hv' : (label v).1 <;> cases hw' : (label w).1 <;>
          cases hu' : (label u).1 <;> simp_all
      have hlabel := cell_unique hu hwp hs'
      by_cases huw : u = w
      · subst u
        simp [weights, he]
      · have hn₁ : ¬ Edge v u := fun h => huw (edge_unique h he hlabel)
        have hn₂ : ¬ Edge w u := fun h => h.side hs'.symm
        have hn₃ : u ≠ v := fun h => hs (congrArg (fun z => (label z).1) h)
        simp [weights, hn₁, hn₂, hn₃, huw]
  · have hs : score (label u) p.1 = 0 :=
      le_antisymm (le_of_not_gt hu) (score_nonneg ..)
    simp [weights, hs]

-- The positive coordinates record the vertices above the cells containing the point.
def coverSet : Set (Space × (Vertex → ℝ)) :=
  {z | ∃ v, z.1.1 ∈ cell (label v) ∧ z.2 = weights z.1 v}
abbrev Cover := ↥coverSet

def projection (z : Cover) : Space := z.1.1
def value (z : Cover) (v : Vertex) : ℝ := z.1.2 v

theorem continuous_projection : Continuous projection :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_value (v : Vertex) : Continuous (fun z : Cover => value z v) :=
  (continuous_apply v).comp (continuous_snd.comp continuous_subtype_val)

theorem value_nonneg (z : Cover) (v : Vertex) : 0 ≤ value z v := by
  obtain ⟨w, _, hw⟩ := z.2
  change 0 ≤ z.1.2 v
  rw [hw]
  exact weights_nonneg ..

theorem value_mem {z : Cover} {v : Vertex} (hv : 0 < value z v) :
    (projection z).1 ∈ cell (label v) := by
  obtain ⟨w, _, hw⟩ := z.2
  change 0 < z.1.2 v at hv
  rw [hw] at hv
  exact (weights_pos.mp hv).2

theorem value_eq_weights {z : Cover} {v : Vertex} (hv : 0 < value z v) :
    z.1.2 = weights (projection z) v := by
  obtain ⟨w, hw, he⟩ := z.2
  change 0 < z.1.2 v at hv
  rw [he] at hv
  exact he.trans (weights_change hw hv)

theorem value_edge {z : Cover} {v w : Vertex} (hv : 0 < value z v) (hw : 0 < value z w) :
    w = v ∨ Edge v w := by
  change 0 < z.1.2 w at hw
  rw [value_eq_weights hv] at hw
  exact (weights_pos.mp hw).1

def up (p : Space) (v : Vertex) (h : p.1 ∈ cell (label v)) : Cover :=
  ⟨(p, weights p v), ⟨v, h, rfl⟩⟩

theorem existsUnique_sheet_vertex (z : Cover) (j : Color) (h : (projection z).1 ∈ cell j) :
    ∃! v, label v = j ∧ 0 < value z v := by
  obtain ⟨w, hw, he⟩ := z.2
  have hv : ∀ v, value z v = weights (projection z) w v := fun v => congrFun he v
  simp_rw [hv]
  obtain ⟨v, hvl, hv'⟩ := weights_exists hw h
  refine ⟨v, ⟨hvl, hv'⟩, fun u hu => ?_⟩
  exact weights_at_most_one hu.2 hv' (congrArg Prod.fst (hu.1.trans hvl.symm))

def base (j : Color) : Set Space := {p | p.1 ∈ cell j}

theorem open_base (j : Color) : IsOpen (base j) :=
  isOpen_lt continuous_const ((continuous_score j).comp continuous_subtype_val)

def Sheet (j : Color) := {v : Vertex // label v = j}

instance (j : Color) : TopologicalSpace (Sheet j) := ⊥
instance (j : Color) : DiscreteTopology (Sheet j) := ⟨rfl⟩

def sheet (j : Color) (z : projection ⁻¹' base j) : Sheet j :=
  ⟨(existsUnique_sheet_vertex z.1 j z.2).exists.choose, (existsUnique_sheet_vertex z.1 j z.2).exists.choose_spec.1⟩

theorem sheet_pos (j : Color) (z : projection ⁻¹' base j) :
    0 < value z.1 (sheet j z).1 :=
  (existsUnique_sheet_vertex z.1 j z.2).exists.choose_spec.2

theorem sheet_eq_iff (j : Color) (z : projection ⁻¹' base j) (v : Sheet j) :
    sheet j z = v ↔ 0 < value z.1 v.1 := by
  constructor
  · rintro rfl
    exact sheet_pos j z
  · intro h
    apply Subtype.ext
    have H := existsUnique_sheet_vertex z.1 j z.2
    exact (H.unique ⟨(sheet j z).2, sheet_pos j z⟩ ⟨v.2, h⟩)

theorem continuous_sheet (j : Color) : Continuous (sheet j) := by
  rw [continuous_def]
  intro s _
  have he : sheet j ⁻¹' s =
      ⋃ v ∈ s, {z : projection ⁻¹' base j | 0 < value z.1 v.1} := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hz
      exact ⟨sheet j z, hz, sheet_pos j z⟩
    · rintro ⟨v, hv, hp⟩
      simpa only [(sheet_eq_iff j z v).mpr hp] using hv
  rw [he]
  exact isOpen_iUnion fun v => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const ((continuous_value v.1).comp continuous_subtype_val)

def chart (j : Color) : (projection ⁻¹' base j) ≃ₜ (base j × Sheet j) where
  toFun z := (⟨projection z.1, z.2⟩, sheet j z)
  invFun u := ⟨up u.1.1 u.2.1 (u.2.2.symm ▸ u.1.2), u.1.2⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (value_eq_weights (sheet_pos j z)).symm
  right_inv u := by
    apply Prod.ext
    · rfl
    · apply (sheet_eq_iff j _ _).mpr
      exact weights_pos.mpr ⟨Or.inl rfl, u.2.2.symm ▸ u.1.2⟩
  continuous_toFun := ((continuous_projection.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_sheet j)
  continuous_invFun := by
    classical
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply (continuous_subtype_val.comp continuous_fst).prodMk
    apply continuous_pi
    intro w
    change Continuous (fun u : base j × Sheet j => weights u.1.1 u.2.1 w)
    have h₁ : Continuous (fun u : base j × Sheet j => score (label w) u.1.1.1) :=
      (continuous_score _).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst))
    have h₂ : Continuous (fun u : base j × Sheet j =>
        if w = u.2.1 ∨ Edge u.2.1 w then (1 : ℝ) else 0) :=
      (continuous_of_discreteTopology (f := fun v : Sheet j =>
        if w = v.1 ∨ Edge v.1 w then (1 : ℝ) else 0)).comp continuous_snd
    refine (h₂.mul h₁).congr fun u => ?_
    change (if w = u.2.1 ∨ Edge u.2.1 w then (1 : ℝ) else 0) * _ = _
    unfold weights
    by_cases h : w = u.2.1 ∨ Edge u.2.1 w <;> simp [h]

theorem projection_covering : IsCoveringMap projection := by
  intro p
  obtain ⟨j, hj⟩ := p.2
  exact (show IsEvenlyCovered projection p (Sheet j) from
    ⟨inferInstance, base j, hj, open_base j, (open_base j).preimage continuous_projection,
      chart j, fun _ => rfl⟩).to_isEvenlyCovered_preimage

structure Valid (s : Finset Vertex) (a : Vertex → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ a v
  zero : ∀ v ∉ s, a v = 0
  total : ∑ v ∈ s, a v = 1
  edge : ∀ v w, 0 < a v → 0 < a w → v ≠ w → Edge v w

def geom (s : Finset Vertex) (a : Vertex → ℝ) : Point :=
  mid + ∑ v ∈ s, min 1 (2 * a v) • (center (label v) - mid)

theorem geom_enlarge {s t : Finset Vertex} {a : Vertex → ℝ}
    (h : s ⊆ t) (ha : ∀ v ∉ s, a v = 0) : geom s a = geom t a := by
  unfold geom
  congr 1
  exact Finset.sum_subset h (fun v _ hv => by simp [ha v hv])

theorem Valid.big {s : Finset Vertex} {a : Vertex → ℝ} (h : Valid s a) :
    ∃ v ∈ s, 1 ≤ 2 * a v := by
  classical
  have hex : ∃ v ∈ s, 0 < a v := by
    by_contra! hno
    have hz : ∑ v ∈ s, a v = 0 :=
      Finset.sum_eq_zero fun v hv => le_antisymm (hno v hv) (h.nonneg v)
    linarith [h.total]
  obtain ⟨v, hv, hva⟩ := hex
  by_cases hn : ∃ w ∈ s, v ≠ w ∧ 0 < a w
  · obtain ⟨w, hw, hvw, hwa⟩ := hn
    have hh : ∀ u, u ≠ v → u ≠ w → a u = 0 := by
      intro u huv huw
      refine le_antisymm (le_of_not_gt fun hu => ?_) (h.nonneg u)
      have h₁ := (h.edge u v hu hva huv).side
      have h₂ := (h.edge u w hu hwa huw).side
      have h₃ := (h.edge v w hva hwa hvw).side
      have hb : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False := by decide
      exact hb _ _ _ h₁ h₂ h₃
    have hsum : a v + a w = 1 := by
      have he := Finset.sum_subset (f := a) (show ({v, w} : Finset Vertex) ⊆ s from
        Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hw⟩)
        (fun u _ hu => hh u (fun e => hu (by simp [e])) (fun e => hu (by simp [e])))
      simpa [Finset.sum_pair hvw, h.total] using he
    by_cases hh : 1 ≤ 2 * a v
    · exact ⟨v, hv, hh⟩
    · exact ⟨w, hw, by linarith⟩
  · refine ⟨v, hv, ?_⟩
    have he := Finset.sum_eq_single (s := s) (f := a) v
      (fun w hw hwv => le_antisymm (le_of_not_gt fun hp => hn ⟨w, hw, hwv.symm, hp⟩)
        (h.nonneg w)) (fun he => (he hv).elim)
    linarith [h.total]

theorem geom_cell {s : Finset Vertex} {a : Vertex → ℝ} (h : Valid s a)
    {v : Vertex} (hv : v ∈ s) (ha : 1 ≤ 2 * a v) :
    geom s a ∈ cell (label v) := by
  classical
  have hvp : 0 < a v := by linarith
  have he (i : Fin 4) (hi : i = idx (label v).1 ∨ i = jdx (label v).1) :
      geom s a i = center (label v) i := by
    have hz (w : Vertex) (hw : w ≠ v) :
        min 1 (2 * a w) * (center (label w) i - mid i) = 0 := by
      by_cases hp : 0 < a w
      · have ho := center_other (h.edge v w hvp hp hw.symm).side
        rcases hi with rfl | rfl
        · rw [ho.1, sub_self, mul_zero]
        · rw [ho.2, sub_self, mul_zero]
      · simp [le_antisymm (le_of_not_gt hp) (h.nonneg w)]
    simp only [geom, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Finset.sum_eq_single v (fun w _ hw => hz w hw) (fun he => (he hv).elim),
      min_eq_left ha, one_mul]
    ring
  rw [mem_cell]
  rw [he _ (Or.inl rfl), he _ (Or.inr rfl)]
  exact mem_cell.mp (center_mem _)

def geomMap {D : Type*} [TopologicalSpace D] (s : Finset Vertex) (a : D → Vertex → ℝ)
    (ha : ∀ x, Valid s (a x)) (hc : ∀ v, Continuous (fun x => a x v)) : C(D, Space) :=
  ⟨fun x => ⟨geom s (a x), by
    obtain ⟨v, hv, h⟩ := (ha x).big
    exact ⟨_, geom_cell (ha x) hv h⟩⟩,
    Continuous.subtype_mk (continuous_const.add
      (continuous_finsetSum s fun v _ =>
        (continuous_const.min (continuous_const.mul (hc v))).smul continuous_const)) _⟩

-- Transfer the weight of a deepest vertex to its parent.
def move (a : Vertex → ℝ) (v : Vertex) (t : I) (w : Vertex) : ℝ := by
  classical
  exact (if w = v then (1 - (t : ℝ)) * a w else a w) +
    if w = parent v then (t : ℝ) * a v else 0

theorem move_nonneg {a : Vertex → ℝ} {s : Finset Vertex} (ha : Valid s a)
    (v : Vertex) (t : I) (w : Vertex) : 0 ≤ move a v t w := by
  classical
  unfold move
  apply add_nonneg
  · split_ifs
    · exact mul_nonneg (sub_nonneg.mpr t.2.2) (ha.nonneg w)
    · exact ha.nonneg w
  · split_ifs
    · exact mul_nonneg t.2.1 (ha.nonneg v)
    · rfl

theorem move_edge {a : Vertex → ℝ} {s : Finset Vertex} (ha : Valid s a)
    {v : Vertex} (hv : v ≠ root) (hm : ∀ w ∈ s, depth w ≤ depth v)
    (t : I) {w u : Vertex} (hw : 0 < move a v t w) (hu : 0 < move a v t u)
    (hne : w ≠ u) : Edge w u := by
  classical
  have alt (z : Vertex) (hz : 0 < move a v t z) : 0 < a z ∨
      (z = parent v ∧ 0 < a v) := by
    by_cases hza : 0 < a z
    · exact Or.inl hza
    · have hzz := le_antisymm (le_of_not_gt hza) (ha.nonneg z)
      have hh := hz
      simp only [move, hzz, mul_zero, ite_self, zero_add] at hh
      split_ifs at hh with hp
      · exact Or.inr ⟨hp, pos_of_mul_pos_right hh t.2.1⟩
      · exact (lt_irrefl _ hh).elim
  have hh (z : Vertex) (hz : 0 < a z) (hva : 0 < a v) (hn : parent v ≠ z) :
      Edge (parent v) z := by
    by_cases he : v = z
    · exact Or.inr ⟨he ▸ hv, by rw [← he]⟩
    · rcases ha.edge v z hva hz he with ⟨_, he'⟩ | ⟨hzr, he'⟩
      · exact (hn he').elim
      · have hzs : z ∈ s := by
          by_contra h
          rw [ha.zero z h] at hz
          exact (lt_irrefl _ hz)
        have hzl := depth_parent hzr
        rw [he'] at hzl
        exact (not_lt_of_ge (hm z hzs) hzl).elim
  rcases alt w hw with hw' | ⟨rfl, hw'⟩ <;> rcases alt u hu with hu' | ⟨he, hu'⟩
  · exact ha.edge w u hw' hu' hne
  · subst u
    exact (hh w hw' hu' hne.symm).symm
  · exact hh u hu' hw' hne
  · exact (hne he.symm).elim

theorem move_valid {a : Vertex → ℝ} {s : Finset Vertex} (ha : Valid s a)
    {v : Vertex} (hvs : v ∈ s) (hv : v ≠ root) (hm : ∀ w ∈ s, depth w ≤ depth v)
    (t : I) : Valid (insert (parent v) s) (move a v t) := by
  classical
  have hsub : s ⊆ insert (parent v) s := Finset.subset_insert ..
  refine ⟨move_nonneg ha v t, ?_, ?_, fun _ _ => move_edge ha hv hm t⟩
  · intro w hw
    have hn := not_or.mp (fun h => hw (Finset.mem_insert.mpr h))
    simp [move, hn.1, ha.zero w hn.2]
  · have hav : ∑ w ∈ insert (parent v) s, a w = 1 :=
      (Finset.sum_subset hsub (fun w _ h => ha.zero w h)).symm.trans ha.total
    have he (w : Vertex) : move a v t w =
        a w - (if v = w then (t : ℝ) * a v else 0) +
          (if parent v = w then (t : ℝ) * a v else 0) := by
      unfold move
      by_cases h : w = v
      · subst w
        by_cases hp : parent v = v <;> simp [hp, eq_comm, Ne.symm] <;> ring
      · by_cases hp : parent v = w <;> simp [h, Ne.symm h, hp, Ne.symm]
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, if_pos (hsub hvs), if_pos (Finset.mem_insert_self _ _), hav]
    ring

theorem move_zero (a : Vertex → ℝ) (v : Vertex) : move a v 0 = a := by
  classical
  funext w
  simp [move]

theorem move_one_at (a : Vertex → ℝ) {v : Vertex} (hv : v ≠ root) :
    move a v 1 v = 0 := by
  classical
  have hn : v ≠ parent v := fun h => (side_parent hv) (congrArg (fun z => (label z).1) h)
  simp [move, hn]

theorem move_valid_end {a : Vertex → ℝ} {s : Finset Vertex} (ha : Valid s a)
    {v : Vertex} (hvs : v ∈ s) (hv : v ≠ root) (hm : ∀ w ∈ s, depth w ≤ depth v) :
    Valid (insert (parent v) (s.erase v)) (move a v 1) := by
  classical
  let t := insert (parent v) (s.erase v)
  have he := move_valid ha hvs hv hm 1
  have hsub : t ⊆ insert (parent v) s := fun w hw => by
    rcases Finset.mem_insert.mp hw with rfl | hm
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hm)
  have hz : ∀ w ∉ t, move a v 1 w = 0 := by
    intro w hw
    by_cases hwv : w = v
    · subst w
      exact move_one_at a hv
    · exact he.zero _ fun h => hw (by simpa [t, hwv] using h)
  exact ⟨he.nonneg, hz, (Finset.sum_subset hsub (fun w _ => hz w)).trans he.total, he.edge⟩

theorem geom_contracts {D : Type*} [TopologicalSpace D] [Nonempty D] (s : Finset Vertex)
    (a : D → Vertex → ℝ) (ha : ∀ x, Valid s (a x))
    (hc : ∀ v, Continuous (fun x => a x v)) : (geomMap s a ha hc).Nullhomotopic := by
  classical
  generalize he : (∑ v ∈ s, depth v) = N
  induction N using Nat.strong_induction_on generalizing s a with
  | h N ih =>
    have hne : s.Nonempty := by
      by_contra! h
      rw [h] at ha
      simpa using (ha (Classical.choice ‹Nonempty D›)).total
    obtain ⟨v, hvs, hm⟩ := Finset.exists_max_image s depth hne
    by_cases hv : v = root
    · have hsr : s = {root} := by
        ext w
        constructor
        · intro hw
          have hd := hm w hw
          rw [hv] at hd
          have hz : depth root = 0 := rfl
          rw [hz] at hd
          exact Finset.mem_singleton.mpr (eq_root_of_depth (Nat.eq_zero_of_le_zero hd))
        · intro hw
          simpa [← Finset.mem_singleton.mp hw, hv] using hvs
      let q : Space := ⟨center (label root), ⟨_, center_mem _⟩⟩
      refine ⟨q, ?_⟩
      have hh : geomMap s a ha hc = ContinuousMap.const _ q := by
        ext x : 1
        apply Subtype.ext
        have hax : a x root = 1 := by simpa [hsr] using (ha x).total
        change geom s (a x) = center (label root)
        simp [geom, hsr, hax]
      rw [hh]
    · let u := insert (parent v) s
      let t := insert (parent v) (s.erase v)
      let b (y : I × D) : Vertex → ℝ := move (a y.2) v y.1
      have hb (y : I × D) : Valid u (b y) := move_valid (ha y.2) hvs hv hm y.1
      have hbc (w : Vertex) : Continuous (fun y : I × D => b y w) := by
        change Continuous (fun y : I × D => move (a y.2) v y.1 w)
        unfold move
        have c (z : Vertex) : Continuous (fun y : I × D => a y.2 z) :=
          (hc z).comp continuous_snd
        have d : Continuous (fun y : I × D => (y.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        apply Continuous.add
        · by_cases h : w = v
          · simp only [if_pos h]
            exact (continuous_const.sub d).mul (c w)
          · simpa only [if_neg h] using c w
        · by_cases h : w = parent v
          · simp only [if_pos h]
            exact d.mul (c v)
          · simp only [if_neg h]
            exact continuous_const
      let a' (x : D) : Vertex → ℝ := b (1, x)
      have ha' (x : D) : Valid t (a' x) := move_valid_end (ha x) hvs hv hm
      have hc' (w : Vertex) : Continuous (fun x : D => a' x w) :=
        (hbc w).comp (continuous_const.prodMk continuous_id)
      have htu : t ⊆ u := Finset.insert_subset_insert _ (Finset.erase_subset _ _)
      have hom : (geomMap s a ha hc).Homotopic (geomMap t a' ha' hc') := by
        refine ⟨⟨geomMap u b hb hbc, ?_, ?_⟩⟩
        · intro x
          apply Subtype.ext
          change geom u (move (a x) v 0) = geom s (a x)
          rw [move_zero]
          exact (geom_enlarge (Finset.subset_insert ..) (ha x).zero).symm
        · intro x
          apply Subtype.ext
          exact (geom_enlarge htu (ha' x).zero).symm
      have hlt : (∑ w ∈ t, depth w) < N := by
        have hr := Finset.sum_erase_add s depth hvs
        have hp := depth_parent hv
        have ht : (∑ w ∈ t, depth w) ≤ (∑ w ∈ s.erase v, depth w) + depth (parent v) := by
          by_cases h : parent v ∈ s.erase v
          · simp [t, Finset.insert_eq_of_mem h]
          · simp [t, Finset.sum_insert h, Nat.add_comm]
        omega
      obtain ⟨p, hp⟩ := ih _ hlt t a' ha' hc' rfl
      exact ⟨p, hom.trans hp⟩

theorem projection_contracts {D : Type*} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    (F : C(D, Cover)) : (⟨projection ∘ F, continuous_projection.comp F.continuous⟩ :
      C(D, Space)).Nullhomotopic := by
  classical
  let U (v : Vertex) : Set D := {x | 0 < value (F x) v}
  have ho (v : Vertex) : IsOpen (U v) :=
    isOpen_lt continuous_const ((continuous_value v).comp F.continuous)
  have hall : (univ : Set D) ⊆ ⋃ v, U v := by
    intro x _
    obtain ⟨v, hv, he⟩ := (F x).2
    exact mem_iUnion.mpr ⟨v, by
      change 0 < (F x).1.2 v
      rw [he]
      exact weights_pos.mpr ⟨Or.inl rfl, hv⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hall
  let total (x : D) : ℝ := ∑ v ∈ s, value (F x) v
  have ht (x : D) : 0 < total x := by
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨hvs, hv'⟩ := mem_iUnion.mp hv
    exact lt_of_lt_of_le hv' (Finset.single_le_sum (fun w _ => value_nonneg (F x) w) hvs)
  let a (x : D) (v : Vertex) := if v ∈ s then value (F x) v / total x else 0
  have hap (x : D) (v : Vertex) (hv : 0 < a x v) : 0 < value (F x) v := by
    by_cases h : v ∈ s
    · exact (div_pos_iff_of_pos_right (ht x)).mp (by simpa [a, h] using hv)
    · simp [a, h] at hv
  have ha (x : D) : Valid s (a x) := by
    refine ⟨fun v => ?_, fun v hv => by simp [a, hv], ?_, fun v w hv hw hn => ?_⟩
    · by_cases h : v ∈ s
      · simpa [a, h] using div_nonneg (value_nonneg (F x) v) (ht x).le
      · simp [a, h]
    · simp only [a]
      calc
        (∑ v ∈ s, if v ∈ s then value (F x) v / total x else 0) =
            ∑ v ∈ s, value (F x) v / total x :=
          Finset.sum_congr rfl fun v hv => if_pos hv
        _ = 1 := by rw [← Finset.sum_div]; exact div_self (ht x).ne'
    · exact (value_edge (hap x v hv) (hap x w hw)).resolve_left hn.symm
  have hc (v : Vertex) : Continuous (fun x : D => a x v) := by
    by_cases h : v ∈ s
    · simp only [a, if_pos h]
      exact ((continuous_value v).comp F.continuous).div
        (continuous_finsetSum s fun w _ => (continuous_value w).comp F.continuous)
        (fun x => (ht x).ne')
    · simp only [a, if_neg h]
      exact continuous_const
  let G := geomMap s a ha hc
  let f : C(D, Space) := ⟨projection ∘ F, continuous_projection.comp F.continuous⟩
  have hlin (y : I × D) :
      (1 - (y.1 : ℝ)) • (f y.2).1 + (y.1 : ℝ) • (G y.2).1 ∈ spaceSet := by
    obtain ⟨v, hv, h⟩ := (ha y.2).big
    have hp : 0 < a y.2 v := by linarith
    exact ⟨label v, convex_cell _ (value_mem (hap y.2 v hp)) (geom_cell (ha y.2) hv h)
      (sub_nonneg.mpr y.1.2.2) y.1.2.1 (by ring)⟩
  have H : f.Homotopic G := by
    refine ⟨⟨⟨fun y => ⟨_, hlin y⟩, ?_⟩, ?_, ?_⟩⟩
    · have cf : Continuous (fun y : I × D => (f y.2).1) :=
        continuous_subtype_val.comp (f.continuous.comp continuous_snd)
      have cg : Continuous (fun y : I × D => (G y.2).1) :=
        continuous_subtype_val.comp (G.continuous.comp continuous_snd)
      have ct : Continuous (fun y : I × D => (y.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ct).smul cf |>.add (ct.smul cg)).subtype_mk _
    · intro x
      apply Subtype.ext
      change (1 - ((0 : I) : ℝ)) • (f x).1 + ((0 : I) : ℝ) • (G x).1 = (f x).1
      simp
    · intro x
      apply Subtype.ext
      change (1 - ((1 : I) : ℝ)) • (f x).1 + ((1 : I) : ℝ) • (G x).1 = (G x).1
      simp
  obtain ⟨q, hq⟩ := geom_contracts s a ha hc
  exact ⟨q, H.trans hq⟩

abbrev Box (n : ℕ) := Fin n → I

theorem boundary_lift_constant (n : ℕ) (hn : 2 ≤ n) {F : C(Box n, Cover)}
    {x : Space} (hf : ∀ u ∈ Cube.boundary (Fin n), projection (F u) = x)
    {u : Box n} (hu : u ∈ Cube.boundary (Fin n)) :
    F u = F (fun _ => 0) := by
  classical
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have within (a b : Box n) (i : Fin n) (h : a i = b i)
      (hi : a i = 0 ∨ a i = 1) : F a = F b := by
    let d (t : I) (j : Fin n) := Icc.convexComb (a j) (b j) t
    have hc : Continuous d := continuous_pi fun j => Icc.continuous_convexComb (a j) (b j)
    have hb (t : I) : d t ∈ Cube.boundary (Fin n) := by
      refine ⟨i, ?_⟩
      change Icc.convexComb (a i) (b i) t = 0 ∨ Icc.convexComb (a i) (b i) t = 1
      simpa [← h] using hi
    have he := projection_covering.const_of_comp (F.continuous.comp hc)
      (fun t t' => (hf _ (hb t)).trans (hf _ (hb t')).symm) 0 1
    have h₀ : d 0 = a := funext fun j => Icc.convexComb_zero _ _
    have h₁ : d 1 = b := funext fun j => Icc.convexComb_one _ _
    change F (d 0) = F (d 1) at he
    simpa only [h₀, h₁] using he
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := exists_ne i
  let b : Box n := fun k => if k = i then u i else 0
  exact (within u b i (by simp [b]) hi).trans
    (within b (fun _ => 0) j (by simp [b, hj]) (Or.inl (by simp [b, hj])))

theorem cube_contracts (n : ℕ) (hn : 2 ≤ n) {x : Space}
    (f : GenLoop (Fin n) Space x) :
    ∃ q, ∃ H : f.1.Homotopy (ContinuousMap.const _ q),
      ∀ t u, u ∈ Cube.boundary (Fin n) → H (t, u) = H (t, fun _ => 0) := by
  let p := f.1 (fun _ => 0)
  obtain ⟨j, hj⟩ := p.2
  obtain ⟨v, hv⟩ := label_exists j
  let e := up p v (hv.symm ▸ hj)
  let d : C(I × Box n, Box n) := ⟨fun y i => y.1 * y.2 i, continuous_pi fun i => by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))⟩
  let H := f.1.comp d
  let c : C(Box n, Cover) := ContinuousMap.const _ e
  have H0 (x : Box n) : H (0, x) = projection (c x) := by
    change f.1 (fun i => 0 * x i) = p
    simp [p]
  let L := projection_covering.liftHomotopy H c H0
  let F : C(Box n, Cover) := L.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have he (u : Box n) : projection (F u) = f.1 u := by
    change projection (L (1, u)) = f.1 u
    have hh := congrFun (projection_covering.liftHomotopy_lifts H c H0) (1, u)
    change projection (L (1, u)) = f.1 (fun i => 1 * u i) at hh
    simpa using hh
  let R := range F
  let : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_range F.continuous)
  let : Nonempty R := ⟨⟨F (fun _ => 0), mem_range_self _⟩⟩
  let K : C(R, Cover) := ⟨Subtype.val, continuous_subtype_val⟩
  let D : C(Box n, R) := ⟨fun u => ⟨F u, mem_range_self _⟩, F.continuous.subtype_mk _⟩
  obtain ⟨q, ⟨G⟩⟩ := projection_contracts K
  let A : C(I × Box n, Space) := G.toContinuousMap.comp
    ⟨fun y => (y.1, D y.2), continuous_fst.prodMk (D.continuous.comp continuous_snd)⟩
  refine ⟨q, ⟨A, ?_, ?_⟩, ?_⟩
  · intro u
    change G (0, D u) = f.1 u
    exact (G.apply_zero _).trans (he u)
  · intro u
    exact G.apply_one _
  · intro t u hu
    change G (t, D u) = G (t, D (fun _ => 0))
    apply congrArg (fun y => G y)
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    exact boundary_lift_constant n hn (fun w hw => (he w).trans (GenLoop.boundary f w hw)) hu

-- Compress the cube map into an inner cube and use the collar to fix the boundary.
def rescale (x : I) : I :=
  ⟨max 0 (min 1 (2 * (x : ℝ) - 1 / 2)), le_max_left ..,
    max_le (by norm_num) (min_le_left ..)⟩

def window (x : I) : I :=
  ⟨min 1 (min (4 * (x : ℝ)) (4 * (1 - (x : ℝ)))),
    le_min (by norm_num) (le_min (by linarith [x.2.1]) (by linarith [x.2.2])),
    min_le_left ..⟩

theorem continuous_rescale : Continuous rescale := by
  unfold rescale
  fun_prop

theorem continuous_window : Continuous window := by
  unfold window
  fun_prop

theorem window_zero : window 0 = 0 := by
  apply Subtype.ext
  norm_num [window]

theorem window_one : window 1 = 0 := by
  apply Subtype.ext
  norm_num [window]

theorem rescale_zero : rescale 0 = 0 := by
  apply Subtype.ext
  norm_num [rescale]

theorem rescale_one : rescale 1 = 1 := by
  apply Subtype.ext
  norm_num [rescale]

theorem rescale_edge {x : I} (h : window x ≠ 1) : rescale x = 0 ∨ rescale x = 1 := by
  by_cases h₁ : (x : ℝ) ≤ 1 / 4
  · left
    apply Subtype.ext
    change max 0 (min 1 (2 * (x : ℝ) - 1 / 2)) = 0
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  · by_cases h₂ : (3 : ℝ) / 4 ≤ (x : ℝ)
    · right
      apply Subtype.ext
      change max 0 (min 1 (2 * (x : ℝ) - 1 / 2)) = 1
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    · exfalso
      apply h
      apply Subtype.ext
      change min 1 (min (4 * (x : ℝ)) (4 * (1 - (x : ℝ)))) = 1
      exact min_eq_left (le_min (by linarith) (by linarith))

def level {n : ℕ} (u : Box n) : I := ∏ i, window (u i)

def inner {n : ℕ} (u : Box n) : Box n := fun i => rescale (u i)

theorem continuous_level (n : ℕ) : Continuous (@level n) := by
  unfold level
  apply continuous_finsetProd
  intro i _
  exact continuous_window.comp (continuous_apply i)

theorem continuous_inner (n : ℕ) : Continuous (@inner n) :=
  continuous_pi fun i => continuous_rescale.comp (continuous_apply i)

theorem level_boundary {n : ℕ} {u : Box n} (hu : u ∈ Cube.boundary (Fin n)) :
    level u = 0 := by
  obtain ⟨i, hi⟩ := hu
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rcases hi with hi | hi <;>
    rw [hi] <;> first | exact window_zero | exact window_one)

theorem inner_boundary {n : ℕ} {u : Box n} (h : level u ≠ 1) :
    inner u ∈ Cube.boundary (Fin n) := by
  have hx : ∃ i, window (u i) ≠ 1 := by
    by_contra! h'
    exact h (Finset.prod_eq_one fun i _ => h' i)
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, rescale_edge hi⟩

theorem continuous_time_level (n : ℕ) : Continuous (fun y : I × Box n => y.1 * level y.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp ((continuous_level n).comp continuous_snd))

theorem loop_contracts (n : ℕ) (hn : 2 ≤ n) {x : Space} (f : GenLoop (Fin n) Space x) :
    GenLoop.Homotopic f GenLoop.const := by
  let z : Box n := fun _ => 0
  have hz : f.1 z = x := GenLoop.boundary f _ ⟨⟨0, by omega⟩, Or.inl rfl⟩
  obtain ⟨q, H, Hbd⟩ := cube_contracts n hn f
  let g : C(Box n, Space) := f.1.comp ⟨inner, continuous_inner n⟩
  let k : C(Box n, Space) :=
    H.toContinuousMap.comp ⟨fun u => (level u, z), (continuous_level n).prodMk continuous_const⟩
  have bound (u : Box n) (hu : u ∈ Cube.boundary (Fin n)) (t : I) :
      (fun i => Icc.convexComb (u i) (inner u i) t) ∈ Cube.boundary (Fin n) := by
    obtain ⟨i, hi⟩ := hu
    refine ⟨i, ?_⟩
    change Icc.convexComb (u i) (rescale (u i)) t = 0 ∨
      Icc.convexComb (u i) (rescale (u i)) t = 1
    rcases hi with hi | hi
    · simp [hi, rescale_zero]
    · simp [hi, rescale_one]
  have firstHom : f.1.HomotopicRel g (Cube.boundary (Fin n)) := by
    let d : C(I × Box n, Box n) := ⟨fun y i => Icc.convexComb (y.2 i) (inner y.2 i) y.1,
      continuous_pi fun i => by
        have h₁ : Continuous (fun y : I × Box n => y.2 i) :=
          (continuous_apply i).comp continuous_snd
        have h₂ : Continuous (fun y : I × Box n => inner y.2 i) :=
          continuous_rescale.comp h₁
        exact Icc.continuous_convexComb_prod.comp (h₁.prodMk (h₂.prodMk continuous_fst))⟩
    refine ⟨⟨⟨f.1.comp d, ?_, ?_⟩, ?_⟩⟩
    · intro u
      change f.1 (fun i => Icc.convexComb (u i) (inner u i) 0) = f.1 u
      simp
    · intro u
      change f.1 (fun i => Icc.convexComb (u i) (inner u i) 1) = f.1 (inner u)
      simp
    · intro t u hu
      change f.1 (d (t, u)) = f.1 u
      exact (GenLoop.boundary f _ (bound u hu t)).trans (GenLoop.boundary f _ hu).symm
  have secondHom : g.HomotopicRel k (Cube.boundary (Fin n)) := by
    let d : C(I × Box n, I × Box n) :=
      ⟨fun y => (y.1 * level y.2, inner y.2),
        (continuous_time_level n).prodMk ((continuous_inner n).comp continuous_snd)⟩
    refine ⟨⟨⟨H.toContinuousMap.comp d, ?_, ?_⟩, ?_⟩⟩
    · intro u
      change H (0 * level u, inner u) = f.1 (inner u)
      simpa only [zero_mul] using H.apply_zero (inner u)
    · intro u
      change H (1 * level u, inner u) = H (level u, z)
      rw [one_mul]
      by_cases h : level u = 1
      · rw [h, H.apply_one, H.apply_one]
        rfl
      · exact Hbd _ _ (inner_boundary h)
    · intro t u hu
      change H (t * level u, inner u) = f.1 (inner u)
      rw [level_boundary hu, mul_zero, H.apply_zero]
  have lastHom : (ContinuousMap.const (Box n) x).HomotopicRel k (Cube.boundary (Fin n)) := by
    let d : C(I × Box n, I × Box n) := ⟨fun y => (y.1 * level y.2, z),
      (continuous_time_level n).prodMk continuous_const⟩
    refine ⟨⟨⟨H.toContinuousMap.comp d, ?_, ?_⟩, ?_⟩⟩
    · intro u
      change H (0 * level u, z) = x
      rw [zero_mul, H.apply_zero, hz]
    · intro u
      change H (1 * level u, z) = H (level u, z)
      rw [one_mul]
    · intro t u hu
      change H (t * level u, z) = x
      rw [level_boundary hu, mul_zero, H.apply_zero, hz]
  exact firstHom.trans (secondHom.trans lastHom.symm)

theorem higher_trivial (n : ℕ) (hn : 2 ≤ n) (x : Space) :
    Subsingleton (HomotopyGroup.Pi n Space x) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      exact Quotient.sound ((loop_contracts n hn a).trans (loop_contracts n hn b).symm)

end

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_18752.main := by
  dsimp only
  rw [← OMA_Helpers.spaceSet_eq]
  exact ⟨OMA_Helpers.space_pathConnected, OMA_Helpers.higher_trivial⟩
