import OMAStatements.S_mo_466361

open OMA.S_mo_466361

theorem OMA.solution : type_of% @OMA.S_mo_466361.main := by
  intro X Y edge
  constructor
  · intro x y I J hI hJ
    constructor
    · intro heq
      have step (u v) (h : (remainingGraph edge x y).Adj u v) :
          selected (edge := edge) (x := x) (y := y) I J u ↔ selected I J v := by
        have cross (a : {u : X // ¬ edge u y}) (b : {v : Y // ¬ edge x v})
            (hab : edge a b) : (a : X) ∈ I ↔ (b : Y) ∈ J := by
          have hm : ((a : X), (b : Y)) ∈ leftEdgeSet edge x I ↔
              ((a : X), (b : Y)) ∈ rightEdgeSet edge y J := by rw [heq]
          exact ⟨fun ha => (hm.mp ⟨hab, ha, b.property⟩).2.2,
            fun hb => (hm.mpr ⟨hab, a.property, hb⟩).2.1⟩
        cases u with
        | inl a =>
          cases v with
          | inl b => exact False.elim h
          | inr b => exact cross a b h
        | inr b =>
          cases v with
          | inl a => exact (cross a b h).symm
          | inr a => exact False.elim h
      intro u v huv
      obtain ⟨w⟩ := huv
      induction w with
      | nil => rfl
      | cons h w ih => exact (step _ _ h).trans ih
    · intro h
      ext p
      obtain ⟨a, b⟩ := p
      change (edge a b ∧ a ∈ I ∧ ¬ edge x b) ↔
        (edge a b ∧ ¬ edge a y ∧ b ∈ J)
      have cross (hab : edge a b) (ha : ¬ edge a y) (hb : ¬ edge x b) :
          a ∈ I ↔ b ∈ J := by
        apply h (Sum.inl ⟨a, ha⟩) (Sum.inr ⟨b, hb⟩)
        have hadj : (remainingGraph edge x y).Adj (Sum.inl ⟨a, ha⟩) (Sum.inr ⟨b, hb⟩) := hab
        exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
      constructor
      · rintro ⟨hab, ha, hb⟩
        exact ⟨hab, hI ha, (cross hab (hI ha) hb).mp ha⟩
      · rintro ⟨hab, ha, hb⟩
        exact ⟨hab, (cross hab ha (hJ hb)).mpr hb, hJ hb⟩
  · intro I
    constructor
    · rintro ⟨J, heq⟩
      classical
      by_cases hempty : incidenceProduct edge I = ∅
      · exact Or.inl hempty
      right
      obtain ⟨⟨⟨x, y⟩, z⟩, hx, hxy, hz⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      have hiff (u : X) (v w : Y) :
          (u ∈ I ∧ ¬ edge u v ∧ ∃ a ∈ I, edge a w) ↔
            ((v, w) ∈ J ∧ ¬ edge u v ∧ edge u w) := by
        change ((u, v), w) ∈ incidenceProduct edge I ↔
          ((u, v), w) ∈ restrictedIncidences edge J
        rw [heq]
      have hxe (w : Y) (hw : ∃ a ∈ I, edge a w) : edge x w :=
        ((hiff x y w).mp ⟨hx, hxy, hw⟩).2.2
      have hclass (u : X) (hu : u ∈ I) (w : Y) : edge u w ↔ edge x w := by
        refine ⟨fun hw => hxe w ⟨u, hu, hw⟩, ?_⟩
        intro hw
        have huy : ¬ edge u y := fun hy => hxy (hxe y ⟨u, hu, hy⟩)
        exact ((hiff u y w).mp ⟨hu, huy, x, hx, hw⟩).2.2
      have hdist (u : X) (v w : Y) (hxv : ¬ edge x v) (hxw : edge x w)
          (huv : ¬ edge u v) (huw : edge u w) : u ∈ I := by
        have hJ : (v, w) ∈ J := ((hiff x v w).mp ⟨hx, hxv, x, hx, hxw⟩).1
        exact ((hiff u v w).mpr ⟨hJ, huv, huw⟩).1
      refine ⟨x, ?_, ⟨y, hxy⟩, ⟨z, hxe z hz⟩, hdist⟩
      ext u
      change u ∈ I ↔ ∀ w, edge u w ↔ edge x w
      exact ⟨hclass u, fun hu =>
        hdist u y z hxy (hxe z hz) (fun hy => hxy ((hu y).mp hy))
          ((hu z).mpr (hxe z hz))⟩
    · rintro (hempty | ⟨x, hI, _, _, hdist⟩)
      · refine ⟨∅, ?_⟩
        rw [hempty]
        ext p
        simp [restrictedIncidences]
      · refine ⟨{q | ¬ edge x q.1 ∧ edge x q.2}, ?_⟩
        ext p
        obtain ⟨⟨u, v⟩, w⟩ := p
        change (u ∈ I ∧ ¬ edge u v ∧ ∃ a ∈ I, edge a w) ↔
          ((¬ edge x v ∧ edge x w) ∧ ¬ edge u v ∧ edge u w)
        have hclass (a : X) (ha : a ∈ I) (b : Y) : edge a b ↔ edge x b := by
          rw [hI] at ha
          exact ha b
        constructor
        · rintro ⟨hu, huv, a, ha, haw⟩
          have hxw := (hclass a ha w).mp haw
          exact ⟨⟨fun hxv => huv ((hclass u hu v).mpr hxv), hxw⟩, huv,
            (hclass u hu w).mpr hxw⟩
        · rintro ⟨⟨hxv, hxw⟩, huv, huw⟩
          have hu := hdist u v w hxv hxw huv huw
          exact ⟨hu, huv, u, hu, huw⟩
