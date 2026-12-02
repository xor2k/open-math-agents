import OMAStatements.S_mo_456890

namespace OMA.S_mo_456890

private theorem eq_of_common_points {l m : Set (ℝ × ℝ)} {x y : ℝ × ℝ}
    (hl : IsLine l) (hm : IsLine m) (hxy : x ≠ y)
    (hxl : x ∈ l) (hyl : y ∈ l) (hxm : x ∈ m) (hym : y ∈ m) : l = m := by
  suffices canonical : ∀ {s : Set (ℝ × ℝ)}, IsLine s → x ∈ s → y ∈ s →
      s = {p | (y.1 - x.1) * (p.2 - x.2) = (y.2 - x.2) * (p.1 - x.1)} by
    exact (canonical hl hxl hyl).trans (canonical hm hxm hym).symm
  intro s hs hx hy
  obtain ⟨a, b, c, hab, rfl⟩ := hs
  change a * x.1 + b * x.2 = c at hx
  change a * y.1 + b * y.2 = c at hy
  ext p
  change (a * p.1 + b * p.2 = c) ↔
    (y.1 - x.1) * (p.2 - x.2) = (y.2 - x.2) * (p.1 - x.1)
  constructor
  · intro hp
    rcases hab with ha | hb
    · apply (mul_left_cancel₀ ha)
      linear_combination (p.2 - x.2) * (hy - hx) - (y.2 - x.2) * (hp - hx)
    · apply (mul_left_cancel₀ hb)
      linear_combination (y.1 - x.1) * (hp - hx) - (p.1 - x.1) * (hy - hx)
  · intro hp
    by_cases h : y.1 = x.1
    · have h' : y.2 - x.2 ≠ 0 := by
        intro hz
        exact hxy (Prod.ext h.symm (sub_eq_zero.mp hz).symm)
      apply (mul_left_cancel₀ h')
      linear_combination (p.2 - x.2) * (hy - hx) - a * hp + (y.2 - x.2) * hx
    · apply (mul_left_cancel₀ (sub_ne_zero.mpr h))
      linear_combination (p.1 - x.1) * (hy - hx) + b * hp + (y.1 - x.1) * hx

private theorem finite_pts {L : Set (Set (ℝ × ℝ))} (hL : L.Finite)
    (hLines : ∀ l ∈ L, IsLine l) : (pts L).Finite := by
  let pairs := {q ∈ L ×ˢ L | q.1 ≠ q.2}
  have hpairs : pairs.Finite := (hL.prod hL).subset fun _ hq => hq.1
  have hfibers (q : Set (ℝ × ℝ) × Set (ℝ × ℝ)) (hq : q ∈ pairs) :
      (q.1 ∩ q.2).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra hxy
    exact hq.2 (eq_of_common_points (hLines _ hq.1.1) (hLines _ hq.1.2) hxy
      hx.1 hy.1 hx.2 hy.2)
  apply (hpairs.biUnion hfibers).subset
  rintro p ⟨l, hl, m, hm, hne, hpl, hpm⟩
  exact Set.mem_iUnion₂.mpr ⟨(l, m), ⟨⟨hl, hm⟩, hne⟩, ⟨hpl, hpm⟩⟩

private theorem finite_lns {E : Set (ℝ × ℝ)} (hE : E.Finite) : (lns E).Finite := by
  let pairs := {q ∈ E ×ˢ E | q.1 ≠ q.2}
  have hpairs : pairs.Finite := (hE.prod hE).subset fun _ hq => hq.1
  have hfibers (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ pairs) :
      {l | IsLine l ∧ q.1 ∈ l ∧ q.2 ∈ l}.Finite := by
    apply Set.Subsingleton.finite
    intro l hl m hm
    exact eq_of_common_points hl.1 hm.1 hq.2 hl.2.1 hl.2.2 hm.2.1 hm.2.2
  apply (hpairs.biUnion hfibers).subset
  rintro l ⟨hl, x, hx, y, hy, hne, hxl, hyl⟩
  exact Set.mem_iUnion₂.mpr ⟨(x, y), ⟨⟨hx, hy⟩, hne⟩, ⟨hl, hxl, hyl⟩⟩

private theorem finite_iterates {L : Set (Set (ℝ × ℝ))} (hL : L.Finite)
    (hLines : ∀ l ∈ L, IsLine l) (n : ℕ) :
    (phi^[n] L).Finite ∧ (∀ l ∈ phi^[n] L, IsLine l) := by
  induction n with
  | zero => exact ⟨hL, hLines⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨finite_lns (finite_pts ih.1 ih.2), fun _ h => h.1⟩

private def graph (r s : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 = r * p.2 + s}

private def vertical (x : ℝ) : Set (ℝ × ℝ) := graph 0 x

private def horizontal (y : ℝ) : Set (ℝ × ℝ) := {p | p.2 = y}

private theorem graph_isLine (r s : ℝ) : IsLine (graph r s) := by
  refine ⟨1, -r, s, Or.inl one_ne_zero, ?_⟩
  ext p
  change p.1 = r * p.2 + s ↔ 1 * p.1 + -r * p.2 = s
  constructor <;> intro h <;> linear_combination h

private theorem horizontal_isLine (y : ℝ) : IsLine (horizontal y) := by
  refine ⟨0, 1, y, Or.inr one_ne_zero, ?_⟩
  ext p
  change p.2 = y ↔ 0 * p.1 + 1 * p.2 = y
  simp

private theorem vertical_injective : Function.Injective vertical := by
  intro x y heq
  have hx : (x, (0 : ℝ)) ∈ vertical x := by simp [vertical, graph]
  rw [heq] at hx
  simpa [vertical, graph] using hx

private theorem point_of_graph_horizontal {L : Set (Set (ℝ × ℝ))} {r s x y : ℝ}
    (hg : graph r s ∈ L) (hh : horizontal y ∈ L) (hx : x = r * y + s) :
    (x, y) ∈ pts L := by
  refine ⟨graph r s, hg, horizontal y, hh, ?_, hx, rfl⟩
  intro heq
  have hp : (r * (y + 1) + s, y + 1) ∈ graph r s := rfl
  rw [heq] at hp
  change y + 1 = y at hp
  linarith

private def frame (t : ℝ) : Set (Set (ℝ × ℝ)) :=
  {vertical 0, vertical t, horizontal 0, horizontal 1, horizontal 2}

private theorem frame_point {L : Set (Set (ℝ × ℝ))} {t x y : ℝ}
    (hframe : frame t ⊆ L) (hx : x = 0 ∨ x = t) (hy : y = 0 ∨ y = 1 ∨ y = 2) :
    (x, y) ∈ pts L := by
  have hv : vertical x ∈ L := hframe (by rcases hx with rfl | rfl <;> simp [frame])
  have hh : horizontal y ∈ L := hframe (by rcases hy with rfl | rfl | rfl <;> simp [frame])
  exact point_of_graph_horizontal hv hh (by simp)

private theorem frame_persists {L : Set (Set (ℝ × ℝ))} {t : ℝ}
    (ht : t ≠ 0) (hframe : frame t ⊆ L) : frame t ⊆ phi L := by
  have hv (x : ℝ) (hx : x = 0 ∨ x = t) : vertical x ∈ phi L := by
    refine ⟨graph_isLine 0 x, (x, 0), frame_point hframe hx (by simp), (x, 1),
      frame_point hframe hx (by simp), by norm_num, ?_, ?_⟩ <;> simp [vertical, graph]
  have hh (y : ℝ) (hy : y = 0 ∨ y = 1 ∨ y = 2) : horizontal y ∈ phi L := by
    exact ⟨horizontal_isLine y, (0, y), frame_point hframe (Or.inl rfl) hy,
      (t, y), frame_point hframe (Or.inr rfl) hy, by simpa using Ne.symm ht, rfl, rfl⟩
  intro l hl
  simp only [frame, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact hv 0 (by simp)
  · exact hv t (by simp)
  · exact hh 0 (by simp)
  · exact hh 1 (by simp)
  · exact hh 2 (by simp)

/-- The two joins through the middle point on the right meet the outer rows at abscissa (2t). -/
private theorem frame_doubles {L : Set (Set (ℝ × ℝ))} {t : ℝ}
    (ht : t ≠ 0) (hframe : frame t ⊆ L) : frame (2 * t) ⊆ phi (phi L) := by
  have hkeep := frame_persists ht hframe
  have hmiddle := frame_point hframe (x := t) (y := 1) (by simp) (by simp)
  have hup : graph t 0 ∈ phi L := by
    refine ⟨graph_isLine t 0, (0, 0), frame_point hframe (by simp) (by simp),
      (t, 1), hmiddle, by norm_num, ?_, ?_⟩ <;> simp [graph]
  have hdown : graph (-t) (2 * t) ∈ phi L := by
    refine ⟨graph_isLine (-t) (2 * t), (0, 2), frame_point hframe (by simp) (by simp),
      (t, 1), hmiddle, by norm_num, ?_, ?_⟩
    · change (0 : ℝ) = -t * 2 + 2 * t
      ring
    · change t = -t * 1 + 2 * t
      ring
  have htop : (2 * t, 2) ∈ pts (phi L) :=
    point_of_graph_horizontal hup (hkeep (by simp [frame])) (by ring)
  have hbottom : (2 * t, 0) ∈ pts (phi L) :=
    point_of_graph_horizontal hdown (hkeep (by simp [frame])) (by ring)
  have hnew : vertical (2 * t) ∈ phi (phi L) := by
    refine ⟨graph_isLine 0 (2 * t), (2 * t, 0), hbottom, (2 * t, 2), htop, by norm_num,
      ?_, ?_⟩ <;> simp [vertical, graph]
  have hstay := frame_persists ht hkeep
  intro l hl
  simp only [frame, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hnew | exact hstay (by simp [frame])

private theorem frame_in_iterate (n : ℕ) :
    frame ((2 : ℝ) ^ n) ⊆ phi^[2 * n] (frame 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    exact frame_doubles (by positivity) ih

end OMA.S_mo_456890

open OMA.S_mo_456890

theorem OMA.solution : type_of% @OMA.S_mo_456890.main := by
  have hfinite : (frame 1).Finite := by simp [frame]
  have hlines : ∀ l ∈ frame 1, IsLine l := by
    intro l hl
    simp only [frame, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact graph_isLine 0 _ | exact horizontal_isLine _
  refine ⟨frame 1, hfinite, hlines, ?_⟩
  rintro ⟨K, hK⟩
  let f (n : ℕ) := vertical ((2 : ℝ) ^ (K + n))
  have hinj : Function.Injective f := by
    intro n m h
    exact Nat.add_left_cancel (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2)
      (by norm_num) (vertical_injective h))
  have hsubset : Set.range f ⊆ phi^[K] (frame 1) := by
    rintro l ⟨n, rfl⟩
    rw [← hK (2 * (K + n)) (by omega)]
    exact frame_in_iterate (K + n) (by simp [f, frame])
  exact Set.infinite_range_of_injective hinj ((finite_iterates hfinite hlines K).1.subset hsubset)
