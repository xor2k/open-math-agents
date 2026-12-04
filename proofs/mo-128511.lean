import OMAStatements.S_mo_128511

open OMA.S_mo_128511

namespace WiringInvariant

def Lane (D : Diagram) (v : ℕ) (i : Bool) : Prop :=
  v ∈ D.nodes ∧ match D.kind v with
    | .crossing _ => True
    | .strand => i = false

def paint (c : ℕ → Bool → Bool) : Port → Bool
  | .bIn b => match b with | .TL => true | .BR => false
  | .bOut b => match b with | .TR => true | .BL => false
  | .nodeIn v i => c v i
  | .nodeOut v i => c v i

def Painted (D : Diagram) (c : ℕ → Bool → Bool) : Prop :=
  ∀ p, isSource D.nodes D.kind p → paint c p = paint c (D.wire p)

def Good (D : Diagram) : Prop := ∃ c, Painted D c

lemma source_paint {D : Diagram} {c d : ℕ → Bool → Bool} {p : Port}
    (h : ∀ v ∈ D.nodes, ∀ i, c v i = d v i)
    (hp : isSource D.nodes D.kind p) : paint c p = paint d p := by
  cases p with
  | bIn b => rfl
  | bOut b => exact False.elim hp
  | nodeIn v i => exact False.elim hp
  | nodeOut v i => exact h v hp.1 i

lemma target_paint {D : Diagram} {c d : ℕ → Bool → Bool} {p : Port}
    (h : ∀ v ∈ D.nodes, ∀ i, c v i = d v i)
    (hp : isTarget D.nodes D.kind p) : paint c p = paint d p := by
  cases p with
  | bIn b => exact False.elim hp
  | bOut b => rfl
  | nodeIn v i => exact h v hp.1 i
  | nodeOut v i => exact False.elim hp

structure InsertData (D E : Diagram) (u : ℕ) : Prop where
  fresh : u ∉ D.nodes
  nodes_eq : E.nodes = insert u D.nodes
  kind_new : E.kind u = .strand
  kind_old : ∀ w ∈ D.nodes, E.kind w = D.kind w

lemma insert_source {D E : Diagram} {u : ℕ} (h : InsertData D E u) (p : Port) :
    isSource E.nodes E.kind p ↔ isSource D.nodes D.kind p ∨ p = .nodeOut u false := by
  cases p with
  | bIn b => simp [isSource]
  | bOut b => simp [isSource]
  | nodeIn v i => simp [isSource]
  | nodeOut v i =>
    by_cases hv : v = u
    · subst v
      simp [isSource, h.nodes_eq, h.kind_new, h.fresh]
    · by_cases hm : v ∈ D.nodes
      · simp [isSource, h.nodes_eq, h.kind_old v hm, hm, hv]
      · simp [isSource, h.nodes_eq, hm, hv]

lemma subdivide_good {D E : Diagram} {u : ℕ} {a : Port}
    (h : InsertData D E u) (ha : isSource D.nodes D.kind a)
    (haWire : E.wire a = .nodeIn u false)
    (huWire : E.wire (.nodeOut u false) = D.wire a)
    (hWire : ∀ p, isSource D.nodes D.kind p → p ≠ a → E.wire p = D.wire p) :
    Good D ↔ Good E := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    let d : ℕ → Bool → Bool := fun w i => if w = u then paint c a else c w i
    have hd : ∀ w ∈ D.nodes, ∀ i, d w i = c w i := by
      intro w hw i
      have hw' : w ≠ u := by
        rintro rfl
        exact h.fresh hw
      simp [d, hw']
    refine ⟨d, ?_⟩
    intro p hp
    rcases (insert_source h p).mp hp with hp | rfl
    · by_cases hpa : p = a
      · subst p
        rw [haWire, source_paint hd ha]
        simp [paint, d]
      · rw [hWire p hp hpa, source_paint hd hp, target_paint hd (D.wire_mem p hp)]
        exact hc p hp
    · rw [huWire, target_paint hd (D.wire_mem a ha)]
      simpa [paint, d] using hc a ha
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro p hp
    have hp' := (insert_source h p).mpr (Or.inl hp)
    by_cases hpa : p = a
    · subst p
      have h₁ := hc a hp'
      have h₂ := hc (.nodeOut u false) ((insert_source h _).mpr (Or.inr rfl))
      rw [haWire] at h₁
      rw [huWire] at h₂
      exact h₁.trans h₂
    · simpa only [hWire p hp hpa] using hc p hp'

lemma loop_good {D E : Diagram} {u : ℕ}
    (h : InsertData D E u)
    (huWire : E.wire (.nodeOut u false) = .nodeIn u false)
    (hWire : ∀ p, isSource D.nodes D.kind p → E.wire p = D.wire p) :
    Good D ↔ Good E := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro p hp
    rcases (insert_source h p).mp hp with hp | rfl
    · rw [hWire p hp]
      exact hc p hp
    · rw [huWire]
      rfl
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro p hp
    simpa only [hWire p hp] using hc p ((insert_source h p).mpr (Or.inl hp))

def splitOut (v l r : ℕ) (p : Port) : Port :=
  if p = .nodeOut v false then .nodeOut l false
  else if p = .nodeOut v true then .nodeOut r false else p

def splitIn (v l r : ℕ) (p : Port) : Port :=
  if p = .nodeIn v false then .nodeIn l false
  else if p = .nodeIn v true then .nodeIn r false else p

structure SplitData (D E : Diagram) (s : Bool) (v l r : ℕ) : Prop where
  mem : v ∈ D.nodes
  crossing : D.kind v = .crossing s
  distinct : l ≠ r
  fresh_left : l ∉ D.nodes.erase v
  fresh_right : r ∉ D.nodes.erase v
  nodes_eq : E.nodes = insert l (insert r (D.nodes.erase v))
  kind_left : E.kind l = .strand
  kind_right : E.kind r = .strand
  kind_old : ∀ w ∈ D.nodes.erase v, E.kind w = D.kind w
  wire_eq : ∀ p, isSource D.nodes D.kind p →
    E.wire (splitOut v l r p) = splitIn v l r (D.wire p)

variable {D E : Diagram} {s : Bool} {v l r : ℕ}

lemma split_source {p : Port} (h : SplitData D E s v l r)
    (hp : isSource D.nodes D.kind p) : isSource E.nodes E.kind (splitOut v l r p) := by
  cases p with
  | bIn b => simp [splitOut, isSource]
  | bOut b => exact False.elim hp
  | nodeIn w i => exact False.elim hp
  | nodeOut w i =>
    change Lane D w i at hp
    by_cases hw : w = v
    · subst w
      cases i <;> simp [splitOut, isSource, h.nodes_eq, h.kind_left, h.kind_right]
    · have hm : w ∈ D.nodes.erase v := Finset.mem_erase.mpr ⟨hw, hp.1⟩
      have ha : Lane E w i :=
        ⟨by simp [h.nodes_eq, hm], by simpa only [h.kind_old w hm] using hp.2⟩
      have ha' : isSource E.nodes E.kind (.nodeOut w i) := ha
      simpa [splitOut, hw] using ha'

lemma split_cover {p : Port} (h : SplitData D E s v l r)
    (hp : isSource E.nodes E.kind p) :
    ∃ q, isSource D.nodes D.kind q ∧ splitOut v l r q = p := by
  cases p with
  | bIn b => exact ⟨.bIn b, trivial, by simp [splitOut]⟩
  | bOut b => exact False.elim hp
  | nodeIn w i => exact False.elim hp
  | nodeOut w i =>
    change Lane E w i at hp
    by_cases hl : w = l
    · subst w
      have hi : i = false := by simpa only [h.kind_left] using hp.2
      subst i
      exact ⟨.nodeOut v false, by simp [isSource, h.mem, h.crossing], by simp [splitOut]⟩
    · by_cases hr : w = r
      · subst w
        have hi : i = false := by simpa only [h.kind_right] using hp.2
        subst i
        exact ⟨.nodeOut v true, by simp [isSource, h.mem, h.crossing], by simp [splitOut]⟩
      · have hm : w ∈ D.nodes.erase v := by
          simpa [h.nodes_eq, hl, hr] using hp.1
        obtain ⟨hv, hw⟩ := Finset.mem_erase.mp hm
        have ha : Lane D w i := ⟨hw, by rw [← h.kind_old w hm]; exact hp.2⟩
        exact ⟨.nodeOut w i, ha, by simp [splitOut, hv]⟩

def SplitColors (D : Diagram) (v l r : ℕ) (c d : ℕ → Bool → Bool) : Prop :=
  d l false = c v false ∧ d r false = c v true ∧
    ∀ w ∈ D.nodes.erase v, ∀ i, d w i = c w i

lemma split_source_paint {c d : ℕ → Bool → Bool} {p : Port}
    (hc : SplitColors D v l r c d) (hp : isSource D.nodes D.kind p) :
    paint d (splitOut v l r p) = paint c p := by
  cases p with
  | bIn b => simp [splitOut, paint]
  | bOut b => exact False.elim hp
  | nodeIn w i => exact False.elim hp
  | nodeOut w i =>
    change Lane D w i at hp
    by_cases hw : w = v
    · subst w
      cases i
      · simpa [splitOut, paint] using hc.1
      · simpa [splitOut, paint] using hc.2.1
    · have hm : w ∈ D.nodes.erase v := Finset.mem_erase.mpr ⟨hw, hp.1⟩
      simpa [splitOut, paint, hw] using hc.2.2 w hm i

lemma split_target_paint {c d : ℕ → Bool → Bool} {p : Port}
    (hc : SplitColors D v l r c d) (hp : isTarget D.nodes D.kind p) :
    paint d (splitIn v l r p) = paint c p := by
  cases p with
  | bIn b => exact False.elim hp
  | bOut b => simp [splitIn, paint]
  | nodeOut w i => exact False.elim hp
  | nodeIn w i =>
    change Lane D w i at hp
    by_cases hw : w = v
    · subst w
      cases i
      · simpa [splitIn, paint] using hc.1
      · simpa [splitIn, paint] using hc.2.1
    · have hm : w ∈ D.nodes.erase v := Finset.mem_erase.mpr ⟨hw, hp.1⟩
      simpa [splitIn, paint, hw] using hc.2.2 w hm i

lemma splice_good (h : SplitData D E s v l r) : Good D ↔ Good E := by
  constructor
  · rintro ⟨c, hc⟩
    let d : ℕ → Bool → Bool := fun w i =>
      if w = l then c v false else if w = r then c v true else c w i
    have hd : SplitColors D v l r c d := by
      refine ⟨by simp [d], by simp [d, Ne.symm h.distinct], ?_⟩
      intro w hw i
      have hl : w ≠ l := by
        rintro rfl
        exact h.fresh_left hw
      have hr : w ≠ r := by
        rintro rfl
        exact h.fresh_right hw
      simp [d, hl, hr]
    refine ⟨d, ?_⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := split_cover h hp
    rw [h.wire_eq q hq, split_source_paint hd hq, split_target_paint hd (D.wire_mem q hq)]
    exact hc q hq
  · rintro ⟨d, hd⟩
    let c : ℕ → Bool → Bool := fun w i =>
      if w = v then (if i then d r false else d l false) else d w i
    have hc : SplitColors D v l r c d := by
      refine ⟨by simp [c], by simp [c], ?_⟩
      intro w hw i
      simp [c, (Finset.mem_erase.mp hw).1]
    refine ⟨c, ?_⟩
    intro p hp
    simpa only [h.wire_eq p hp, split_source_paint hc hp,
      split_target_paint hc (D.wire_mem p hp)] using hd _ (split_source h hp)

lemma move_good {D E : Diagram} (h : Move D E) : Good D ↔ Good E := by
  induction h with
  | subdivide D E u a hf ha hn hk ho hw1 hw2 hw =>
    exact subdivide_good ⟨hf, hn, hk, ho⟩ ha hw1 hw2 hw
  | splice D E s v l r hm hc hd hl hr hn hkl hkr ho hw =>
    exact splice_good ⟨hm, hc, hd, hl, hr, hn, hkl, hkr, ho, hw⟩
  | addLoop D E u hf hn hk ho hu hw =>
    exact loop_good ⟨hf, hn, hk, ho⟩ hu hw
  | symm D E h ih => exact ih.symm

lemma reach_good {D E : Diagram} (h : Reachable D E) (hd : Good D) : Good E := by
  induction h with
  | refl => exact hd
  | tail _ hm ih => exact (move_good hm).mp ih

lemma lhs_good : Good r2dLHS := by
  refine ⟨fun w i => if w = 0 then !i else false, ?_⟩
  intro p hp
  cases p with
  | bIn b => cases b <;> rfl
  | bOut b => exact False.elim hp
  | nodeIn v i => exact False.elim hp
  | nodeOut v i =>
    have hv := hp.1
    change v ∈ ({0, 1} : Finset ℕ) at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> cases i <;> rfl

lemma rhs_bad : ¬ Good r2dRHS := by
  rintro ⟨c, hc⟩
  have hh := hc (.bIn .TL) trivial
  change true = false at hh
  cases hh

end WiringInvariant

theorem OMA.solution : type_of% @OMA.S_mo_128511.main := by
  intro h
  exact WiringInvariant.rhs_bad (WiringInvariant.reach_good h WiringInvariant.lhs_good)
