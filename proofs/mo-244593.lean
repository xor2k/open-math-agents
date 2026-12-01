import OMAStatements.S_mo_244593

namespace OMA_mo_244593

open Finset OMA.S_mo_244593

private theorem mem_neighbors {p q : Cell} :
    q ∈ neighbors p ↔ ∃ d ∈ steps, d + p = q := by
  exact mem_image

private theorem neighbors_symm {p q : Cell} (h : q ∈ neighbors p) :
    p ∈ neighbors q := by
  obtain ⟨d, hd, rfl⟩ := mem_neighbors.mp h
  have hn : -d ∈ steps := by
    simp only [steps, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  exact mem_neighbors.mpr ⟨-d, hn, by abel⟩

private theorem mem_frontier {A : Shape} {q : Cell} :
    q ∈ frontier A ↔ (∃ p ∈ A, q ∈ neighbors p) ∧ q ∉ A := by
  simp [OMA.S_mo_244593.frontier]

-- A nonempty subset that is closed under occupied neighbors is the entire shape.
private def Connected (A : Shape) : Prop :=
  ∀ T : Shape, T ⊆ A → T.Nonempty →
    (∀ p ∈ T, ∀ q ∈ neighbors p, q ∈ A → q ∈ T) → A ⊆ T

private theorem connected_singleton (p : Cell) : Connected {p} := by
  intro T hT ⟨q, hq⟩ _ r hr
  have e := mem_singleton.mp (hT hq)
  simpa [mem_singleton.mp hr, ← e] using hq

private theorem Connected.insert_of_frontier {A : Shape} (hA : Connected A)
    {q : Cell} (hq : q ∈ frontier A) : Connected (insert q A) := by
  obtain ⟨⟨p, hp, hpq⟩, _⟩ := mem_frontier.mp hq
  intro T hT ⟨v, hv⟩ hclosed
  have hnonempty : (T ∩ A).Nonempty := by
    rcases mem_insert.mp (hT hv) with he | h
    · subst v
      exact ⟨p, mem_inter.mpr ⟨hclosed q hv p (neighbors_symm hpq)
        (mem_insert_of_mem hp), hp⟩⟩
    · exact ⟨v, mem_inter.mpr ⟨hv, h⟩⟩
  have hsub : A ⊆ T ∩ A :=
    hA _ inter_subset_right hnonempty fun r hr s hrs hs =>
      mem_inter.mpr ⟨hclosed r (mem_inter.mp hr).1 s hrs (mem_insert_of_mem hs), hs⟩
  intro u hu
  rcases mem_insert.mp hu with he | hu
  · subst u
    exact hclosed p (mem_inter.mp (hsub hp)).1 q hpq (mem_insert_self _ _)
  · exact (mem_inter.mp (hsub hu)).1

private theorem grow_subset_card {k : ℕ} {S A : Shape} (h : A ∈ grow k S) :
    S ⊆ A ∧ A.card = S.card + k := by
  induction k generalizing S with
  | zero =>
    have e : A = S := by simpa [grow] using h
    subst A
    simp
  | succ k ih =>
    obtain ⟨q, hq, h⟩ := mem_biUnion.mp (show A ∈ (frontier S).biUnion _ from h)
    obtain ⟨hsub, hcard⟩ := ih h
    refine ⟨(subset_insert _ _).trans hsub, ?_⟩
    rw [hcard, card_insert_of_notMem (mem_frontier.mp hq).2]
    omega

private theorem connected_of_grow {k : ℕ} {S A : Shape} (h : A ∈ grow k S)
    (hS : Connected S) : Connected A := by
  induction k generalizing S with
  | zero =>
    have e : A = S := by simpa [grow] using h
    simpa [e] using hS
  | succ k ih =>
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp (show A ∈ (frontier S).biUnion _ from h)
    exact ih h (hS.insert_of_frontier hq)

private theorem mem_grow_of_connected {k : ℕ} {S A : Shape} (hA : Connected A)
    (hS : S.Nonempty) (hsub : S ⊆ A) (hcard : A.card = S.card + k) :
    A ∈ grow k S := by
  induction k generalizing S with
  | zero =>
    have e : S = A := eq_of_subset_of_card_le hsub (by omega)
    simp [e, grow]
  | succ k ih =>
    have hex : ∃ q ∈ frontier S, q ∈ A := by
      by_contra! h
      have h' := hA S hsub hS (fun p hp q hq hqa =>
        by_contra fun hn => h q (mem_frontier.mpr ⟨⟨p,hp,hq⟩,hn⟩) hqa)
      have := card_le_card h'
      omega
    obtain ⟨q,hq,hqa⟩ := hex
    refine mem_biUnion.mpr ⟨q,hq,ih (insert_nonempty _ _) (insert_subset hqa hsub) ?_⟩
    rw [card_insert_of_notMem (mem_frontier.mp hq).2]
    omega

private theorem mem_shift {d p : Cell} {A : Shape} :
    p ∈ shift d A ↔ p - d ∈ A := by
  simp only [shift, mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa using hq
  · intro h
    exact ⟨p-d,h,sub_add_cancel _ _⟩

private theorem shift_add_mem {d p : Cell} {A : Shape} :
    p + d ∈ shift d A ↔ p ∈ A := by simp [mem_shift]

private theorem shift_card (d : Cell) (A : Shape) : (shift d A).card = A.card :=
  card_image_of_injective _ (fun _ _ h => add_right_cancel h)

private theorem shift_zero (A : Shape) : shift 0 A = A := by
  ext p
  simp [mem_shift]

private theorem shift_shift (d e : Cell) (A : Shape) :
    shift d (shift e A) = shift (d+e) A := by
  ext p
  simp only [mem_shift, sub_add_eq_sub_sub]

private theorem neighbors_add {p q d : Cell} :
    q + d ∈ neighbors (p+d) ↔ q ∈ neighbors p := by
  simp only [mem_neighbors, ← add_assoc, add_right_cancel_iff]

private theorem connected_shift {A : Shape} (hA : Connected A) (d : Cell) :
    Connected (shift d A) := by
  intro T hT hnon hclosed
  have hsub : shift (-d) T ⊆ A := by
    intro p hp
    have := hT ((shift_add_mem (d := -d)).mp (by simpa [mem_shift] using hp : (p+d) + -d ∈ shift (-d) T))
    simpa [mem_shift] using this
  have hn : (shift (-d) T).Nonempty := by
    obtain ⟨p,hp⟩ := hnon
    exact ⟨p + -d, shift_add_mem.mpr hp⟩
  have hall := hA _ hsub hn (by
    intro p hp q hq hqa
    rw [mem_shift, sub_neg_eq_add] at hp ⊢
    exact hclosed _ hp _ (neighbors_add.mpr hq) (shift_add_mem.mpr hqa))
  intro p hp
  have := hall (mem_shift.mp hp)
  simpa [mem_shift] using this

private theorem square_grown : square ∈ grow 3 {0} := by
  refine mem_biUnion.mpr ⟨(1,0), ?_, mem_biUnion.mpr ⟨(0,1), ?_,
    mem_biUnion.mpr ⟨(1,1), ?_, ?_⟩⟩⟩ <;> decide

private theorem square_connected : Connected square :=
  connected_of_grow square_grown (connected_singleton 0)

private theorem square_card : square.card = 4 := by decide

private theorem anchor_mem {A : Shape} {p : Cell} :
    p ∈ anchors square A ↔ shift p square ⊆ A := by
  rw [anchors, mem_filter]
  exact and_iff_right_of_imp fun h => h (mem_image.mpr ⟨0, by decide, zero_add p⟩)

private theorem anchors_shift (d : Cell) (A : Shape) :
    anchors square (shift d A) = shift d (anchors square A) := by
  ext p
  rw [mem_shift, anchor_mem, anchor_mem]
  constructor
  · intro h q hq
    have h' : q + d ∈ shift p square := by
      rw [← show d + (p-d) = p by abel, ← shift_shift]
      exact shift_add_mem.mpr hq
    exact shift_add_mem.mp (h h')
  · intro h q hq
    apply mem_shift.mpr
    apply h
    rw [← show -d + p = p-d by abel, ← shift_shift]
    simpa [sub_eq_add_neg] using (shift_add_mem.mpr hq : q + -d ∈ shift (-d) (shift p square))

private theorem anchors_shift_card (d : Cell) (A : Shape) :
    (anchors square (shift d A)).card = (anchors square A).card := by
  rw [anchors_shift, shift_card]

private def ClosedVacancies (A U : Shape) : Prop :=
  Disjoint U A ∧ ∀ p ∈ U, neighbors p ⊆ U ∪ A

-- Peeling leaves the greatest subset closed under neighbors modulo the occupied cells.
private theorem interior_properties (A T : Shape) :
    interior A T ⊆ T ∧ peel A (interior A T) = interior A T ∧
      ∀ U : Shape, U ⊆ T → (∀ p ∈ U, neighbors p ⊆ U ∪ A) → U ⊆ interior A T := by
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rw [OMA.S_mo_244593.interior.eq_1]
    split_ifs with h
    · exact ⟨Subset.rfl, h, fun _ hs _ => hs⟩
    · have hsub : peel A T ⊆ T := filter_subset _ _
      have hlt : (peel A T).card < n := hcard ▸ card_lt_card (hsub.ssubset_of_ne h)
      obtain ⟨hi, hfix, hmax⟩ := ih _ hlt (peel A T) rfl
      refine ⟨hi.trans hsub, hfix, fun U hU hclosed => hmax U ?_ hclosed⟩
      intro p hp
      exact mem_filter.mpr ⟨hU hp, (hclosed p hp).trans (union_subset_union_left hU)⟩

private theorem step_neighbor (p : Cell) {d : Cell} (hd : d ∈ steps) :
    d+p ∈ neighbors p := mem_neighbors.mpr ⟨d,hd,rfl⟩

private theorem closed_bound {A U : Shape} (h : ClosedVacancies A U)
    (f : Cell → ℤ) {d : Cell} (hd : d ∈ steps) (hinc : ∀ p, f (d+p) = f p+1)
    (r : ℤ) (hr : ∀ p ∈ A, f p ≤ r) {p : Cell} (hp : p ∈ U) : f p ≤ r := by
  obtain ⟨q,hq,hmax⟩ := exists_max_image U f ⟨p,hp⟩
  have hn := mem_union.mp (h.2 q hq (step_neighbor q hd))
  rcases hn with hn | hn
  · have := hmax _ hn
    rw [hinc] at this
    omega
  · have := hr _ hn
    rw [hinc] at this
    exact (hmax _ hp).trans (by omega)

private theorem mem_axisRange {r : ℕ} {x : ℤ} :
    x ∈ axisRange r ↔ -(r : ℤ) ≤ x ∧ x ≤ r := by
  simp only [axisRange, mem_image, mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩
    omega
  · intro hx
    refine ⟨(x+r).toNat, ?_, ?_⟩ <;> omega

private theorem closed_in_box {A U : Shape} (h : ClosedVacancies A U) : U ⊆ box A := by
  have hr (q : Cell) (hq : q ∈ A) : q.1.natAbs + q.2.natAbs ≤ radius A :=
    le_sup (f := fun p : Cell => p.1.natAbs + p.2.natAbs) hq
  intro p hp
  have hx := closed_bound h Prod.fst (d := (1,0)) (by decide)
    (by intro q; change 1 + _ = _ + 1; omega) (radius A) (by intro q hq; have := hr q hq; omega) hp
  have hy := closed_bound h Prod.snd (d := (0,1)) (by decide)
    (by intro q; change 1 + _ = _ + 1; omega) (radius A) (by intro q hq; have := hr q hq; omega) hp
  have hnx := closed_bound h (fun q => -q.1) (d := (-1,0)) (by decide)
    (by intro q; change -(-1 + q.1) = -q.1 + 1; omega)
    (radius A) (by intro q hq; have := hr q hq; omega) hp
  have hny := closed_bound h (fun q => -q.2) (d := (0,-1)) (by decide)
    (by intro q; change -(-1 + q.2) = -q.2 + 1; omega)
    (radius A) (by intro q hq; have := hr q hq; omega) hp
  exact mem_product.mpr ⟨mem_axisRange.mpr ⟨by omega, hx⟩,
    mem_axisRange.mpr ⟨by omega, hy⟩⟩

private theorem holeFree_iff (A : Shape) :
    holeFree A = true ↔ ∀ U : Shape, ClosedVacancies A U → U = ∅ := by
  rw [holeFree, beq_iff_eq]
  let I := interior A (box A \ A)
  obtain ⟨hsub,hfix,hmax⟩ := interior_properties A (box A \ A)
  constructor
  · intro he U hu
    have hs : U ⊆ box A \ A := fun p hp =>
      mem_sdiff.mpr ⟨closed_in_box hu hp, disjoint_left.mp hu.1 hp⟩
    have := hmax U hs hu.2
    rw [he] at this
    exact subset_empty.mp this
  · intro h
    apply h I
    refine ⟨disjoint_left.mpr fun p hp => (mem_sdiff.mp (hsub hp)).2, ?_⟩
    intro p hp
    have h' : p ∈ peel A I := by rw [hfix]; exact hp
    exact (mem_filter.mp h').2

private theorem closed_shift {A U : Shape} (h : ClosedVacancies A U) (d : Cell) :
    ClosedVacancies (shift d A) (shift d U) := by
  refine ⟨disjoint_left.mpr fun p hp ha => disjoint_left.mp h.1 (mem_shift.mp hp)
    (mem_shift.mp ha), ?_⟩
  intro p hp q hq
  have hn : q-d ∈ neighbors (p-d) := by
    apply (neighbors_add (d := d)).mp
    simpa only [sub_add_cancel] using hq
  rcases mem_union.mp (h.2 _ (mem_shift.mp hp) hn) with hu | ha
  · exact mem_union_left _ (mem_shift.mpr hu)
  · exact mem_union_right _ (mem_shift.mpr ha)

private theorem holeFree_shift (d : Cell) (A : Shape) : holeFree (shift d A) = holeFree A := by
  have transfer (B : Shape) (e : Cell) (h : holeFree B = true) : holeFree (shift e B) = true := by
    rw [holeFree_iff]
    intro U hU
    have h' := closed_shift hU (-e)
    rw [shift_shift, neg_add_cancel, shift_zero] at h'
    have h0 := (holeFree_iff B).mp h _ h'
    have hc := shift_card (-e) U
    rw [h0, card_empty] at hc
    exact card_eq_zero.mp hc.symm
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    simpa [shift_shift, shift_zero] using transfer _ (-d) h
  · exact transfer A d

private theorem lex_add_le {p q : Cell} (d : Cell) :
    toLex (p+d) ≤ toLex (q+d) ↔ toLex p ≤ toLex q := by
  simp [Prod.Lex.toLex_le_toLex']

private def base (A : Shape) : Cell :=
  if h : A.Nonempty then ofLex ((A.image toLex).min' (h.image _)) else 0

private theorem base_spec {A : Shape} (h : A.Nonempty) :
    base A ∈ A ∧ ∀ p ∈ A, toLex (base A) ≤ toLex p := by
  simp only [base, dif_pos h]
  refine ⟨?_, fun p hp => min'_le _ _ (mem_image_of_mem _ hp)⟩
  obtain ⟨p,hp,he⟩ := mem_image.mp (min'_mem (A.image toLex) (h.image _))
  rwa [← he]

private theorem canonical_normalize {A : Shape} (h : A.Nonempty) :
    Canonical (shift (-base A) A) := by
  obtain ⟨hb, hmin⟩ := base_spec h
  refine ⟨by simpa [mem_shift] using hb, ?_⟩
  intro p hp
  have h' := (lex_add_le (-base A)).mpr (hmin _ (mem_shift.mp hp))
  simpa [sub_eq_add_neg, add_assoc] using h'

private theorem base_shift_of_canonical {A : Shape} (h : Canonical A) (d : Cell) :
    base (shift d A) = d := by
  have hd : d ∈ shift d A := by simpa [mem_shift] using h.1
  obtain ⟨hb, hmin⟩ := base_spec ⟨d,hd⟩
  apply toLex.injective
  apply le_antisymm (hmin _ hd)
  have hl := (lex_add_le d).mpr (h.2 _ (mem_shift.mp hb))
  change toLex ((0 : Cell)+d) ≤ toLex ((base (shift d A)-d)+d) at hl
  rwa [zero_add, sub_add_cancel] at hl


private theorem square_nonempty : square.Nonempty := ⟨0, by decide⟩

private theorem fixed_spec {k : ℕ} {A : Shape} (h : A ∈ fixed k) :
    Canonical A ∧ Connected A ∧ A.card = k+1 := by
  obtain ⟨hg,hc⟩ := mem_filter.mp h
  exact ⟨hc, connected_of_grow hg (connected_singleton 0),
    by simpa [add_comm] using (grow_subset_card hg).2⟩

private theorem mem_fixed_of_connected {k : ℕ} {A : Shape} (hc : Canonical A)
    (hconn : Connected A) (hn : A.card = k+1) : A ∈ fixed k := by
  refine mem_filter.mpr ⟨mem_grow_of_connected hconn (singleton_nonempty 0)
    (singleton_subset_iff.mpr hc.1) ?_, hc⟩
  simpa [add_comm] using hn

private theorem square_subset_iff {p : Cell} {A : Shape} :
    square ⊆ shift (-p) A ↔ p ∈ anchors square A := by
  rw [anchor_mem]
  constructor
  · intro h q hq
    have h' := (mem_shift.mp hq : q-p ∈ square)
    have h'' := (mem_shift.mp (h h') : q-p - -p ∈ A)
    simpa using h''
  · intro h q hq
    rw [mem_shift, sub_neg_eq_add]
    exact h (mem_image_of_mem _ hq)

-- Move the marked square to the origin and recover the original representative by its least cell.
private theorem marked_card (k : ℕ) (b : Bool) (P : ℕ → Prop) [DecidablePred P] :
    (((sample (k+3) b).filter (fun A => P (anchors square A).card)).sigma
        (anchors square)).card =
      ((squareSeed k b).filter (fun A => P (anchors square A).card)).card := by
  refine card_bij' (fun z _ => shift (-z.2) z.1)
    (fun B _ => ⟨shift (-base B) B, -base B⟩) ?_ ?_ ?_ ?_
  · rintro ⟨A,p⟩ hz
    obtain ⟨ha,hp⟩ := mem_sigma.mp hz
    obtain ⟨hs,hP⟩ := mem_filter.mp ha
    obtain ⟨hf,hb⟩ := mem_filter.mp hs
    obtain ⟨hc,hconn,hn⟩ := fixed_spec hf
    change shift (-p) A ∈ (squareSeed k b).filter (fun A => P (anchors square A).card)
    rw [mem_filter, anchors_shift_card]
    refine ⟨?_, hP⟩
    change shift (-p) A ∈ (grow k square).filter (fun A => (!b || holeFree A) = true)
    rw [mem_filter, holeFree_shift]
    refine ⟨?_, hb⟩
    apply mem_grow_of_connected (connected_shift hconn _) square_nonempty
      (square_subset_iff.mpr hp)
    rw [shift_card, square_card, hn]
    omega
  · intro B hB
    obtain ⟨hs,hP⟩ := mem_filter.mp hB
    obtain ⟨hg,hb⟩ := mem_filter.mp hs
    obtain ⟨hsub,hn⟩ := grow_subset_card hg
    have hnon := square_nonempty.mono hsub
    rw [mem_sigma]
    change (shift (-base B) B ∈ (sample (k+3) b).filter (fun A => P (anchors square A).card)) ∧
      -base B ∈ anchors square (shift (-base B) B)
    constructor
    · rw [mem_filter, anchors_shift_card]
      refine ⟨?_, hP⟩
      change shift (-base B) B ∈ (fixed (k+3)).filter (fun A => (!b || holeFree A) = true)
      rw [mem_filter, holeFree_shift]
      refine ⟨?_, hb⟩
      apply mem_fixed_of_connected (canonical_normalize hnon)
        (connected_shift (connected_of_grow hg square_connected) _)
      rw [shift_card, hn, square_card]
      omega
    · rw [anchors_shift]
      have hzero : (0 : Cell) ∈ anchors square B := by
        rw [anchor_mem, shift_zero]
        exact hsub
      simpa only [zero_add] using (shift_add_mem (d := -base B)).mpr hzero
  · rintro ⟨A,p⟩ hz
    have hc : Canonical A := (fixed_spec
      (mem_filter.mp (mem_filter.mp (mem_sigma.mp hz).1).1).1).1
    change (⟨shift (-base (shift (-p) A)) (shift (-p) A), -base (shift (-p) A)⟩ :
      Sigma (fun _ : Shape => Cell)) = ⟨A,p⟩
    rw [base_shift_of_canonical hc, neg_neg, shift_shift, add_neg_cancel, shift_zero]
  · intro B hB
    change shift (- -base B) (shift (-base B) B) = B
    rw [neg_neg, shift_shift, add_neg_cancel, shift_zero]

private theorem frequency_card (k t : ℕ) (b : Bool) :
    frequency k t b = ((sample k b).filter (fun A => (anchors square A).card = t)).card := by
  unfold frequency sample
  congr 1
  ext A
  simp only [mem_filter]
  tauto

private theorem mean_small (k : ℕ) (b : Bool) (hk : k < 3) : mean k b = 0 := by
  unfold mean
  have hn : ∀ A ∈ sample k b, (anchors square A).card = 0 := by
    intro A hA
    obtain ⟨_,_,hcard⟩ := fixed_spec (mem_filter.mp hA).1
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hh := card_le_card (anchor_mem.mp hp)
    rw [shift_card, square_card, hcard] at hh
    omega
  have hs : (∑ A ∈ sample k b, ((anchors square A).card : ℚ)) = 0 := by
    apply sum_eq_zero
    intro A hA
    simp [hn A hA]
  simp [hs]

private theorem mean_eq (k : ℕ) (b : Bool) :
    mean (k+3) b = (squareSeed k b).card / ((sample (k+3) b).card : ℚ) := by
  have h := marked_card k b (fun _ => True)
  simp only [filter_true, card_sigma] at h
  unfold mean
  congr 1
  exact_mod_cast h

private theorem frequency_eq (k t : ℕ) (b : Bool) :
    frequency (k+3) t b * t =
      ((squareSeed k b).filter (fun A => (anchors square A).card=t)).card := by
  have h := marked_card k b (fun c => c=t)
  rw [card_sigma, sum_const_nat (fun A hA => (mem_filter.mp hA).2)] at h
  rw [frequency_card]
  exact h


private theorem anchor_corners {A : Shape} {p : Cell} :
    p ∈ anchors square A ↔ p ∈ A ∧ (1,0) + p ∈ A ∧ (0,1) + p ∈ A ∧ (1,1) + p ∈ A := by
  rw [anchor_mem]
  simp only [shift, square, image_insert, image_singleton, insert_subset_iff,
    singleton_subset_iff, Prod.mk_zero_zero, zero_add]
  tauto

-- Translating by one unit contributes a new cell beyond the maximum in each occupied fiber.
private theorem card_expand (C : Shape) (d : Cell) (f g : Cell → ℤ)
    (hf : ∀ p, f (p+d) = f p) (hg : ∀ p, g (p+d) = g p + 1) :
    C.card + (C.image f).card ≤ (C ∪ shift d C).card := by
  have hsub : C.image f ⊆ (shift d C \ C).image f := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    let T := C.filter (fun q => f q = f p)
    have hT : T.Nonempty := ⟨p, mem_filter.mpr ⟨hp,rfl⟩⟩
    obtain ⟨q,hq,hmax⟩ := exists_max_image T g hT
    obtain ⟨hqC,hfq⟩ := mem_filter.mp hq
    have hn : q+d ∉ C := by
      intro h
      have := hmax _ (mem_filter.mpr ⟨h, (hf q).trans hfq⟩)
      rw [hg] at this
      omega
    exact mem_image.mpr ⟨q+d, mem_sdiff.mpr ⟨shift_add_mem.mpr hqC,hn⟩,
      (hf q).trans hfq⟩
  have hle := (card_le_card hsub).trans card_image_le
  have hd : Disjoint C (shift d C \ C) := disjoint_sdiff
  have he : C ∪ shift d C = C ∪ (shift d C \ C) := by
    ext p
    simp only [mem_union, mem_sdiff]
    tauto
  rw [he, card_union_of_disjoint hd]
  omega

private theorem anchor_bound {A : Shape} {n : ℕ} (hn : A.card = n) (hpos : 0 < n) :
    (anchors square A).card < n ∧ 4*n ≤ (n+1-(anchors square A).card)^2 := by
  let C := anchors square A
  let E := C ∪ shift (1,0) C
  let F := E ∪ shift (0,1) E
  let u := (C.image Prod.fst).card
  let v := (C.image Prod.snd).card
  change C.card < n ∧ 4*n ≤ (n+1-C.card)^2
  by_cases hC : C.Nonempty
  · have hEA : F ⊆ A := by
      intro p hp
      have hE (q : Cell) (hq : q ∈ E) : q ∈ A ∧ q+(0,1) ∈ A := by
        rcases mem_union.mp hq with h | h
        · have hs := anchor_corners.mp h
          exact ⟨hs.1, by simpa [add_comm] using hs.2.2.1⟩
        · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
          have hs := anchor_corners.mp hr
          refine ⟨by simpa [add_comm] using hs.2.1, ?_⟩
          rw [show r + (1,0) + (0,1) = (1,1) + r by
            rw [add_assoc, show (1,0) + (0,1) = ((1,1) : Cell) by decide, add_comm]]
          exact hs.2.2.2
      rcases mem_union.mp hp with h | h
      · exact (hE p h).1
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        exact (hE q hq).2
    have h1 : C.card + v ≤ E.card :=
      card_expand C (1,0) Prod.snd Prod.fst (by intro p; simp [Prod.snd_add])
        (by intro p; rfl)
    have h2 : E.card + (E.image Prod.fst).card ≤ F.card :=
      card_expand E (0,1) Prod.fst Prod.snd (by intro p; simp [Prod.fst_add])
        (by intro p; rfl)
    have he : u+1 ≤ (E.image Prod.fst).card := by
      obtain ⟨p,hp,hmax⟩ := exists_max_image C Prod.fst hC
      have hnot : p.1 + 1 ∉ C.image Prod.fst := by
        intro h
        obtain ⟨q,hq,he⟩ := mem_image.mp h
        have := hmax q hq
        omega
      have hsub : insert (p.1+1) (C.image Prod.fst) ⊆ E.image Prod.fst := by
        intro x hx
        rcases mem_insert.mp hx with hx | hx
        · subst x
          exact mem_image.mpr ⟨p+((1,0):Cell), mem_union_right _ (shift_add_mem.mpr hp), rfl⟩
        · exact image_subset_image (subset_union_left : C ⊆ E) hx
      have := card_le_card hsub
      rw [card_insert_of_notMem hnot] at this
      exact this
    have hc : C.card ≤ u*v := by
      rw [← card_product]
      exact card_le_card fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
    have hF := card_le_card hEA
    let m := n - C.card - 1
    have hn' : n = C.card + m + 1 := by omega
    have hm : u+v ≤ m := by omega
    have huv : 4*C.card ≤ (u+v)^2 := by nlinarith [sq_nonneg ((u:ℤ) - v)]
    have hsq : (u+v)^2 ≤ m^2 := Nat.pow_le_pow_left hm _
    have ht : 4*C.card ≤ m^2 := huv.trans hsq
    have heq : n+1-C.card = m+2 := by omega
    rw [heq]
    exact ⟨by omega, by nlinarith⟩
  · have he : C.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hC)
    rw [he]
    simp only [Nat.sub_zero]
    exact ⟨hpos, by nlinarith [sq_nonneg ((n : ℤ)-1)]⟩


private def QuadrantIdeal (A : Shape) : Prop :=
  (∀ p ∈ A, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
  ∀ p ∈ A, ∀ q : Cell, 0 ≤ q.1 → 0 ≤ q.2 → q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ A

private theorem ideal_connected {A : Shape} (hA : QuadrantIdeal A) : Connected A := by
  intro T hT ⟨v,hv⟩ hclosed
  have hh (p : Cell) (hp : p ∈ A) : p ∈ T ↔ (0 : Cell) ∈ T := by
    induction hn : p.1.natAbs + p.2.natAbs using Nat.strong_induction_on generalizing p with
    | h n ih =>
      obtain ⟨hx,hy⟩ := hA.1 p hp
      by_cases hz : p = 0
      · simp [hz]
      · have step (q : Cell) (hq : q ∈ A) (hnq : q.1.natAbs + q.2.natAbs < n)
            (he : p ∈ neighbors q) : p ∈ T ↔ (0 : Cell) ∈ T :=
          (show p ∈ T ↔ q ∈ T from
            ⟨fun h => hclosed _ h _ (neighbors_symm he) hq,
              fun h => hclosed _ h _ he hp⟩).trans (ih _ hnq q hq rfl)
        rcases p with ⟨x,y⟩
        change 0 ≤ x at hx
        change 0 ≤ y at hy
        change x.natAbs + y.natAbs = n at hn
        by_cases h : 0 < x
        · apply step (x-1,y)
          · exact hA.2 _ hp _ (by dsimp; omega) hy (by dsimp; omega) le_rfl
          · change (x-1).natAbs + y.natAbs < n
            omega
          · exact mem_neighbors.mpr ⟨(1,0), by decide, Prod.ext (by change 1+(x-1)=x; omega)
              (zero_add _)⟩
        · have e : x = 0 := by omega
          have h' : 0 < y := by
            by_contra! h'
            apply hz
            exact Prod.ext e (by change y = 0; omega)
          apply step (x,y-1)
          · exact hA.2 _ hp _ hx (by dsimp; omega) le_rfl (by dsimp; omega)
          · change x.natAbs + (y-1).natAbs < n
            omega
          · exact mem_neighbors.mpr ⟨(0,1), by decide, Prod.ext (zero_add _)
              (by change 1+(y-1)=y; omega)⟩
  intro p hp
  exact (hh p hp).mpr ((hh v (hT hv)).mp hv)

private theorem ideal_holeFree {A : Shape} (hA : QuadrantIdeal A) : holeFree A = true := by
  rw [holeFree_iff]
  intro U hU
  by_contra! he
  obtain ⟨p,hp⟩ := he
  have hx (q : Cell) (hq : q ∈ U) : 0 ≤ q.1 := by
    have := closed_bound hU (fun v => -v.1) (d := (-1,0)) (by decide)
      (by intro v; change -(-1+v.1) = -v.1+1; omega) 0
      (by intro v hv; have := (hA.1 v hv).1; omega) hq
    omega
  have hy (q : Cell) (hq : q ∈ U) : 0 ≤ q.2 := by
    have := closed_bound hU (fun v => -v.2) (d := (0,-1)) (by decide)
      (by intro v; change -(-1+v.2) = -v.2+1; omega) 0
      (by intro v hv; have := (hA.1 v hv).2; omega) hq
    omega
  let R := U.filter (fun q => q.2 = p.2)
  obtain ⟨q,hq,hmax⟩ := exists_max_image R Prod.fst ⟨p, mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨hqU,hqy⟩ := mem_filter.mp hq
  have hn := mem_union.mp (hU.2 q hqU (step_neighbor q (d := (1,0)) (by decide)))
  rcases hn with hn | hn
  · have hh := hmax ((1,0)+q) (mem_filter.mpr ⟨hn, by change 0+q.2 = p.2; omega⟩)
    change 1+q.1 ≤ q.1 at hh
    omega
  · apply disjoint_left.mp hU.1 hqU
    exact hA.2 _ hn _ (hx q hqU) (hy q hqU) (by change q.1 ≤ 1+q.1; omega)
      (by change q.2 ≤ 0+q.2; omega)

-- The two axes and an initial segment in row order form a finite order ideal.
private noncomputable def bottom (a : ℕ) : Shape := Icc 0 (a : ℤ) ×ˢ {0}

private noncomputable def side (b : ℕ) : Shape := {0} ×ˢ Icc 1 (b : ℤ)

private def rowIndex (a : ℕ) (p : Cell) : ℤ := (p.2-1)*a+p.1-1

private noncomputable def positiveCells (a b t : ℕ) : Shape :=
  (Icc 1 (a : ℤ) ×ˢ Icc 1 (b : ℤ)).filter (fun p => rowIndex a p < t)

private noncomputable def model (a b t : ℕ) : Shape := (bottom a ∪ side b) ∪ positiveCells a b t

private theorem mem_positiveCells {a b t : ℕ} {p : Cell} :
    p ∈ positiveCells a b t ↔
      (1 ≤ p.1 ∧ p.1 ≤ a) ∧ (1 ≤ p.2 ∧ p.2 ≤ b) ∧ rowIndex a p < t := by
  simp [positiveCells, and_assoc]

private theorem model_mem {a b t : ℕ} {p : Cell} :
    p ∈ model a b t ↔ (0 ≤ p.1 ∧ p.1 ≤ a) ∧ (0 ≤ p.2 ∧ p.2 ≤ b) ∧
      (p.1 = 0 ∨ p.2 = 0 ∨ rowIndex a p < t) := by
  simp only [model, bottom, side, mem_union, mem_product, mem_Icc, mem_singleton,
    mem_positiveCells]
  omega

private theorem model_ideal (a b t : ℕ) : QuadrantIdeal (model a b t) := by
  constructor
  · intro p hp
    have h := model_mem.mp hp
    exact ⟨h.1.1,h.2.1.1⟩
  · intro p hp q hx hy hxp hyp
    obtain ⟨⟨hpx,hpa⟩,⟨hpy,hpb⟩,h⟩ := model_mem.mp hp
    apply model_mem.mpr
    refine ⟨⟨hx,hxp.trans hpa⟩,⟨hy,hyp.trans hpb⟩,?_⟩
    by_cases hqx : q.1 = 0
    · exact Or.inl hqx
    by_cases hqy : q.2 = 0
    · exact Or.inr (Or.inl hqy)
    have h' : rowIndex a p < t := by omega
    refine Or.inr (Or.inr (lt_of_le_of_lt ?_ h'))
    have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right hyp 1)
      (Int.natCast_nonneg a)
    unfold rowIndex
    omega

private theorem model_canonical (a b t : ℕ) : Canonical (model a b t) := by
  refine ⟨model_mem.mpr (by change
    (0 ≤ (0:ℤ) ∧ 0 ≤ (a:ℤ)) ∧ (0 ≤ (0:ℤ) ∧ 0 ≤ (b:ℤ)) ∧ _; simp), ?_⟩
  intro p hp
  obtain ⟨hx,hy⟩ := (model_ideal a b t).1 p hp
  change toLex (0 : Cell) ≤ toLex p
  apply Prod.Lex.toLex_le_toLex'.mpr
  exact ⟨hx, fun _ => hy⟩

private theorem model_anchors (a b t : ℕ) :
    shift (1,1) (anchors square (model a b t)) = positiveCells a b t := by
  ext p
  rw [mem_shift, anchor_corners, mem_positiveCells]
  constructor
  · rintro ⟨hp, _, _, hlast⟩
    rw [add_comm ((1,1) : Cell), sub_add_cancel] at hlast
    have h := (model_ideal a b t).1 _ hp
    have hx : 1 ≤ p.1 := by have := h.1; change 0 ≤ p.1-1 at this; omega
    have hy : 1 ≤ p.2 := by have := h.2; change 0 ≤ p.2-1 at this; omega
    have h' := model_mem.mp hlast
    exact ⟨⟨hx,h'.1.2⟩,⟨hy,h'.2.1.2⟩,by omega⟩
  · intro hp
    have hm : p ∈ model a b t := model_mem.mpr (by omega)
    have hi := (model_ideal a b t).2 p hm
    have coord {q : Cell} (hx : p.1-1 ≤ q.1 ∧ q.1 ≤ p.1)
        (hy : p.2-1 ≤ q.2 ∧ q.2 ≤ p.2) : q ∈ model a b t :=
      hi q (by omega) (by omega) hx.2 hy.2
    refine ⟨coord (by change p.1-1 ≤ p.1-1 ∧ p.1-1 ≤ p.1; omega)
      (by change p.2-1 ≤ p.2-1 ∧ p.2-1 ≤ p.2; omega), ?_, ?_, ?_⟩
    · apply coord <;> change _ ≤ _ + (_ - 1) ∧ _ + (_ - 1) ≤ _ <;> omega
    · apply coord <;> change _ ≤ _ + (_ - 1) ∧ _ + (_ - 1) ≤ _ <;> omega
    · simpa only [add_comm ((1,1) : Cell), sub_add_cancel] using hm


private theorem positiveCells_card (a b t : ℕ) (ht : t ≤ a*b) :
    (positiveCells a b t).card = t := by
  by_cases ha : a = 0
  · subst a
    have hz : t = 0 := by simpa using ht
    subst t
    have h : positiveCells 0 b 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := (mem_positiveCells.mp hp).1
      omega
    rw [h, card_empty]
  have ha' : 0 < (a : ℤ) := by omega
  have ht' : (t : ℤ) ≤ (a : ℤ)*b := by exact_mod_cast ht
  calc
    (positiveCells a b t).card = (Ico (0 : ℤ) (t : ℤ)).card := by
      refine card_nbij (rowIndex a) ?_ ?_ ?_
      · intro p hp
        obtain ⟨⟨hx,_⟩,⟨hy,_⟩,hi⟩ := mem_positiveCells.mp hp
        exact mem_Ico.mpr ⟨by unfold rowIndex; nlinarith, hi⟩
      · intro p hp q hq he
        obtain ⟨⟨hp0,hpa⟩,_,_⟩ := mem_positiveCells.mp hp
        obtain ⟨⟨hq0,hqa⟩,_,_⟩ := mem_positiveCells.mp hq
        have hsep {v w : Cell} (hv : v.1 ≤ (a : ℤ)) (hw : 1 ≤ w.1)
            (hy : v.2 < w.2) : rowIndex a v < rowIndex a w := by
          have hm := mul_le_mul_of_nonneg_right (show v.2 ≤ w.2-1 by omega) ha'.le
          unfold rowIndex
          nlinarith
        have hy : p.2 = q.2 := by
          rcases lt_trichotomy p.2 q.2 with hh | hh | hh
          · exact False.elim ((ne_of_lt (hsep hpa hq0 hh)) he)
          · exact hh
          · exact False.elim ((ne_of_lt (hsep hqa hp0 hh)) he.symm)
        apply Prod.ext _ hy
        unfold rowIndex at he
        rw [hy] at he
        omega
      · intro i hi
        obtain ⟨h0,hi⟩ := mem_Ico.mp hi
        have hr0 := Int.emod_nonneg i (ne_of_gt ha')
        have hra := Int.emod_lt_of_pos i ha'
        have hq0 := Int.ediv_nonneg h0 ha'.le
        have hqb : i / (a : ℤ) < b := Int.ediv_lt_of_lt_mul ha' (by
          rw [mul_comm]
          exact hi.trans_le ht')
        have he := Int.emod_add_mul_ediv i (a : ℤ)
        let p : Cell := (i % (a : ℤ)+1, i / (a : ℤ)+1)
        have hindex : rowIndex a p = i := by
          change (i / (a : ℤ)+1-1)*a+(i % (a : ℤ)+1)-1 = i
          rw [add_sub_cancel_right]
          linarith
        refine ⟨p, mem_positiveCells.mpr ⟨?_,?_,by rwa [hindex]⟩, hindex⟩
        · change 1 ≤ i % (a : ℤ)+1 ∧ i % (a : ℤ)+1 ≤ a
          omega
        · change 1 ≤ i / (a : ℤ)+1 ∧ i / (a : ℤ)+1 ≤ b
          omega
    _ = t := by simp [Int.card_Ico]

private theorem model_card (a b t : ℕ) (ht : t ≤ a*b) :
    (model a b t).card = a+b+t+1 := by
  have hxy : Disjoint (bottom a) (side b) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hy := (mem_product.mp hp).2
    have hy' := (mem_product.mp hq).2
    simp only [mem_singleton, mem_Icc] at hy hy'
    omega
  have hz : Disjoint (bottom a ∪ side b) (positiveCells a b t) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨⟨hx,_⟩,⟨hy,_⟩,_⟩ := mem_positiveCells.mp hq
    rcases mem_union.mp hp with hp | hp
    · have h := mem_singleton.mp (mem_product.mp hp).2
      omega
    · have h := mem_singleton.mp (mem_product.mp hp).1
      omega
  unfold model
  rw [card_union_of_disjoint hz, card_union_of_disjoint hxy, positiveCells_card a b t ht]
  unfold bottom side
  simp only [card_product, card_singleton, mul_one, one_mul, Int.card_Icc]
  omega

private theorem realize (k t : ℕ) (hlt : t < k+1) (hsq : 4*(k+1) ≤ (k+2-t)^2) :
    ∃ A ∈ fixed k, holeFree A = true ∧ (anchors square A).card = t := by
  let m := k-t
  let a := m/2
  let b := m-a
  have hm : k = t+m := by omega
  have he : k+2-t = m+2 := by omega
  rw [he] at hsq
  have ht : 4*t ≤ m^2 := by nlinarith
  have hab : a+b = m := by dsimp [a,b]; omega
  have hcases : b = a ∨ b = a+1 := by dsimp [a,b]; omega
  have hprod : t ≤ a*b := by
    have hn : m^2 ≤ 4*(a*b)+1 := by
      rcases hcases with h | h <;> rw [← hab, h] <;> nlinarith
    omega
  refine ⟨model a b t, ?_, ideal_holeFree (model_ideal a b t), ?_⟩
  · apply mem_fixed_of_connected (model_canonical a b t) (ideal_connected (model_ideal a b t))
    rw [model_card a b t hprod]
    omega
  · rw [← shift_card (1,1) (anchors square (model a b t)), model_anchors,
      positiveCells_card a b t hprod]

private theorem frequency_support (k t : ℕ) (b : Bool) :
    0 < frequency k t b ↔ t < k+1 ∧ 4*(k+1) ≤ (k+2-t)^2 := by
  rw [frequency_card, card_pos]
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨hs,ht⟩ := mem_filter.mp hA
    obtain ⟨_,_,hn⟩ := fixed_spec (mem_filter.mp hs).1
    have h := anchor_bound hn (by omega)
    rw [ht] at h
    exact h
  · rintro ⟨hlt,hsq⟩
    obtain ⟨A,hA,hhole,ht⟩ := realize k t hlt hsq
    refine ⟨A, mem_filter.mpr ⟨?_,ht⟩⟩
    exact mem_filter.mpr ⟨hA, by simp [hhole]⟩

end OMA_mo_244593

theorem OMA.solution : type_of% @OMA.S_mo_244593.main :=
  ⟨OMA_mo_244593.mean_small, OMA_mo_244593.mean_eq, OMA_mo_244593.frequency_eq,
    OMA_mo_244593.frequency_support⟩
