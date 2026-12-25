import OMAStatements.S_mo_287871

namespace OMA.P_mo_287871

open OMA.S_mo_287871 Set

abbrev Or : Type 1 := Ordinal.{0}

variable {k l : Or}

lemma mem_dom {p : PF} {a : Or} : a ∈ dom p ↔ ∃ v, p a = some v := by
  simp only [dom, mem_setOf_eq, Option.ne_none_iff_exists']

lemma dom_mono {p q : PF} (h : Le q p) : dom p ⊆ dom q := by
  intro a ha
  obtain ⟨v, hv⟩ := mem_dom.1 ha
  exact mem_dom.2 ⟨v, h a v hv⟩

/-- A part of a condition is a condition. -/
lemma csub {p q : PF} (hq : Cond k q) (h : Le q p) : Cond k p := by
  refine ⟨fun a v hv => hq.maps a v (h a v hv), fun a ha => hq.inacc a (dom_mono h ha),
    fun a ha b v hv => hq.closed a (dom_mono h ha) b v (h b v hv), fun a ha => ?_⟩
  exact (Cardinal.mk_le_mk_of_subset (inter_subset_inter_left _ (dom_mono h))).trans_lt (hq.small a (dom_mono h ha))

lemma inacc_al {a : Or} (h : Inacc a) : Cardinal.aleph0 ≤ Cardinal.lift.{1} a.card := by
  obtain ⟨c, hc, rfl⟩ := h
  rw [Cardinal.card_ord, Cardinal.aleph0_le_lift]
  exact hc.aleph0_lt.le

lemma inacc_card {a b : Or} (h : Inacc b) (hab : a < b) : a.card < b.card := by
  obtain ⟨c, hc, rfl⟩ := h
  rw [Cardinal.card_ord]
  exact Cardinal.lt_ord.1 hab

lemma glue_cond {a u : PF} (ha : Below k l a) (hu : Cond k u) (h1 : ∀ x ∈ dom u, l ≤ x) (hl : Inacc l) :
    Cond k (glue l a u) := by
  have hd : ∀ x ∈ dom (glue l a u), (x < l ∧ x ∈ dom a) ∨ (l ≤ x ∧ x ∈ dom u) := by
    intro x hx
    by_cases h : x < l
    · left; refine ⟨h, ?_⟩
      simpa [dom, glue, h] using hx
    · right; refine ⟨not_lt.1 h, ?_⟩
      simpa [dom, glue, h] using hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x v hv
    by_cases h : x < l
    · simp only [glue, h, if_true] at hv; exact ha.1.maps x v hv
    · simp only [glue, h, if_false] at hv; exact hu.maps x v hv
  · intro x hx
    rcases hd x hx with h | h
    · exact ha.1.inacc x h.2
    · exact hu.inacc x h.2
  · intro x hx b v hv hb
    rcases hd x hx with h | h
    · have hbl := hb.trans h.1
      simp only [glue, hbl, if_true] at hv
      exact ha.1.closed x h.2 b v hv hb
    · by_cases hbl : b < l
      · simp only [glue, hbl, if_true] at hv
        exact (ha.2.1 b v hv).2.trans_le h.1
      · simp only [glue, hbl, if_false] at hv
        exact hu.closed x h.2 b v hv hb
  · intro x hx
    rcases hd x hx with h | h
    · refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) (ha.1.small x h.2)
      rintro y ⟨hy, hyx⟩
      rcases hd y hy with h' | h'
      · exact ⟨h'.2, hyx⟩
      · exact absurd (h'.1.trans_lt hyx) h.1.not_gt
    · have h2 : Cardinal.mk (dom a) < Cardinal.lift.{1} x.card := by
        refine ha.2.2.trans_le (Cardinal.lift_le.2 ?_)
        exact Ordinal.card_le_card h.1
      refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (t := dom a ∪ (dom u ∩ Iio x)) ?_)
        ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt (inacc_al (hu.inacc x h.2)) h2 (hu.small x h.2)))
      rintro y ⟨hy, hyx⟩
      rcases hd y hy with h' | h'
      · exact Or.inl h'.2
      · exact Or.inr ⟨h'.2, hyx⟩

open Classical in
noncomputable def low (l : Or) (q : PF) : PF := fun a => if a < l then q a else none
open Classical in
noncomputable def high (e : Or) (q : PF) : PF := fun a => if e < a then q a else none
open Classical in
/-- The tail T with the value e added at l. -/
noncomputable def pt (l e : Or) (T : PF) : PF := fun a => if a = l then some e else T a

lemma low_le (q : PF) : Le q (low l q) := by
  intro a v hv
  by_cases h : a < l
  · simpa [low, h] using hv
  · simp [low, h] at hv

lemma high_le {e : Or} (q : PF) : Le q (high e q) := by
  intro a v hv
  by_cases h : e < a
  · simpa [high, h] using hv
  · simp [high, h] at hv

lemma low_below {q : PF} (hq : Cond k q) (hl : l ∈ dom q) : Below k l (low l q) := by
  have h0 : ∀ a v, low l q a = some v → a < l ∧ q a = some v := by
    intro a v hv
    by_cases h : a < l
    · exact ⟨h, by simpa [low, h] using hv⟩
    · simp [low, h] at hv
  refine ⟨csub hq (low_le q), fun a v hv => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h0 a v hv
    exact ⟨h1, hq.closed l hl a v h2 h1⟩
  · refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) (hq.small l hl)
    intro a ha
    obtain ⟨v, hv⟩ := mem_dom.1 ha
    obtain ⟨h1, h2⟩ := h0 a v hv
    exact ⟨mem_dom.2 ⟨v, h2⟩, h1⟩

lemma pt_cond {T : PF} {e : Or} (hT : Cond k T) (hle : l ≤ e) (he : e < k) (hl : Inacc l) (h : ∀ a ∈ dom T, e < a) :
    Cond k (pt l e T) := by
  have hd : ∀ x ∈ dom (pt l e T), x = l ∨ x ∈ dom T := by
    intro x hx
    by_cases h : x = l
    · exact Or.inl h
    · right; simpa [dom, pt, h] using hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x v hv
    by_cases hx : x = l
    · simp only [pt, hx, if_true, Option.some.injEq] at hv
      subst hv; subst hx; exact ⟨hle.trans_lt he, he⟩
    · simp only [pt, hx, if_false] at hv; exact hT.maps x v hv
  · intro x hx
    rcases hd x hx with rfl | hx
    · exact hl
    · exact hT.inacc x hx
  · intro x hx b v hv hb
    by_cases hbl : b = l
    · simp only [pt, hbl, if_true, Option.some.injEq] at hv
      subst hv; subst hbl
      rcases hd x hx with rfl | hx
      · exact absurd hb (lt_irrefl _)
      · exact h x hx
    · simp only [pt, hbl, if_false] at hv
      have hb2 := h b (mem_dom.2 ⟨v, hv⟩)
      rcases hd x hx with rfl | hx
      · exact absurd (hb2.trans hb) hle.not_gt
      · exact hT.closed x hx b v hv hb
  · intro x hx
    rcases hd x hx with rfl | hx
    · have : (dom (pt x e T) ∩ Iio x : Set Or) = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_Iio, mem_empty_iff_false, iff_false, not_and]
        intro hy hyx
        rcases hd y hy with rfl | hy
        · exact lt_irrefl _ hyx
        · exact absurd ((h y hy).trans hyx) hle.not_gt
      rw [this, Cardinal.mk_emptyCollection]
      exact Cardinal.aleph0_pos.trans_le (inacc_al hl)
    · refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (t := {l} ∪ (dom T ∩ Iio x)) ?_)
        ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt (inacc_al (hT.inacc x hx)) ?_ (hT.small x hx)))
      · rintro y ⟨hy, hyx⟩
        rcases hd y hy with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h', hyx⟩
      · rw [Cardinal.mk_singleton]
        exact Cardinal.one_lt_aleph0.trans_le (inacc_al (hT.inacc x hx))

lemma pt_dom {T : PF} {e : Or} (hle : l ≤ e) (h : ∀ a ∈ dom T, e < a) : ∀ a ∈ dom (pt l e T), l ≤ a := by
  intro x hx
  by_cases h1 : x = l
  · exact h1.ge
  · exact hle.trans (h x (by simpa [dom, pt, h1] using hx)).le

lemma pt_le {T T' : PF} {e : Or} (h : Le T' T) : Le (pt l e T') (pt l e T) := by
  intro a v hv
  by_cases h1 : a = l
  · simpa [pt, h1] using hv
  · simp only [pt, h1, if_false] at hv ⊢; exact h a v hv

lemma glue_mono {p p' t t' : PF} (h : Le p' p) (h' : Le t' t) : Le (glue l p' t') (glue l p t) := by
  intro a v hv
  by_cases h1 : a < l
  · simp only [glue, h1, if_true] at hv ⊢; exact h a v hv
  · simp only [glue, h1, if_false] at hv ⊢; exact h' a v hv

lemma le_trans' {p q r : PF} (h : Le r q) (h' : Le q p) : Le r p := fun a v hv => h a v (h' a v hv)

/-- The number of conditions below l. -/
lemma count (hl : Inacc l) : Cardinal.mk {p | Below k l p} ≤ Cardinal.lift.{1} (2 ^ l.card) := by
  let f : {p | Below k l p} → Set (Iio l × Iio l) := fun p => {x | p.1 x.1 = some x.2.1}
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    funext a
    apply Option.ext
    intro v
    have h1 : ∀ p : {p | Below k l p}, ∀ q : {p | Below k l p}, f p = f q → p.1 a = some v → q.1 a = some v := by
      intro p q h h2
      have h3 := p.2.2.1 a v h2
      have h4 : ((⟨a, h3.1⟩, ⟨v, h3.2⟩) : Iio l × Iio l) ∈ f p := h2
      rw [h] at h4; exact h4
    exact ⟨h1 p q h, h1 q p h.symm⟩
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_set, ← Cardinal.mul_def, Cardinal.mk_Iio_ordinal,
    Cardinal.mul_eq_self (inacc_al hl), Cardinal.lift_two_power]

/-- A tail T above e, together with a set S of conditions below l which have an extension that decides, with T, the name at l. -/
structure Inv (k l e : Or) (D : PF → Or → Or → Prop) (x : PF × Set PF) : Prop where
  cond : Cond k x.1
  above : ∀ a ∈ dom x.1, e < a
  sub : x.2 ⊆ {p | Below k l p}
  good : ∀ p ∈ x.2, ∃ p', Below k l p' ∧ Le p' p ∧ ∃ b < k, D (glue l p' (pt l e x.1)) l b

lemma exists_fun {R : Or → Or → Prop} (h : ∀ a v v', R a v → R a v' → v = v') :
    ∃ T : PF, ∀ a v, T a = some v ↔ R a v := by
  classical
  refine ⟨fun a => if h : ∃ v, R a v then some h.choose else none, fun a v => ?_⟩
  by_cases h1 : ∃ v, R a v
  · simp only [h1, dif_pos, Option.some.injEq]
    constructor
    · rintro rfl; exact h1.choose_spec
    · intro h2; exact h a _ _ h1.choose_spec h2
  · simp only [h1, dif_neg, not_false_iff]
    constructor
    · intro h2; simp at h2
    · intro h2; exact absurd ⟨v, h2⟩ h1

lemma tail {D : PF → Or → Or → Prop} (hD : Name k D) (hl : Inacc l) {e : Or} (hle : l ≤ e) (he : e < k)
    (hbig : ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ l.card)).ord ≤ e) :
    ∃ T, Cond k T ∧ (∀ a ∈ dom T, e < a) ∧
      ∀ p, Below k l p → ∃ p', Below k l p' ∧ Le p' p ∧ ∃ b < k, D (glue l p' (pt l e T)) l b := by
  classical
  let A := {x : PF × Set PF // Inv k l e D x}
  let r : A → A → Prop := fun x y => x = y ∨ (Le y.1.1 x.1.1 ∧ x.1.2 ⊂ y.1.2)
  have hle' : ∀ {x y : A}, r x y → Le y.1.1 x.1.1 ∧ x.1.2 ⊆ y.1.2 := by
    rintro x y (rfl | h)
    · exact ⟨fun _ _ h => h, Subset.rfl⟩
    · exact ⟨h.1, h.2.subset⟩
  have htr : ∀ {x y z : A}, r x y → r y z → r x z := by
    rintro x y z (rfl | h) h'
    · exact h'
    · right
      have h2 := hle' h'
      exact ⟨le_trans' h2.1 h.1, h.2.trans_subset h2.2⟩
  have hlk : l < k := hle.trans_lt he
  -- unions of chains
  have hchain : ∀ C : Set A, IsChain r C → ∃ ub, ∀ a ∈ C, r a ub := by
    intro C hC
    by_cases hmax : ∃ m ∈ C, ∀ a ∈ C, r a m
    · obtain ⟨m, _, h⟩ := hmax; exact ⟨m, h⟩
    push Not at hmax
    have hdir : ∀ x ∈ C, ∀ y ∈ C, ∃ z ∈ C, r x z ∧ r y z := by
      intro x hx y hy
      rcases eq_or_ne x y with rfl | hne
      · exact ⟨x, hx, Or.inl rfl, Or.inl rfl⟩
      · rcases hC hx hy hne with h | h
        · exact ⟨y, hy, h, Or.inl rfl⟩
        · exact ⟨x, hx, Or.inl rfl, h⟩
    have hup : ∀ x ∈ C, ∃ y ∈ C, x.1.2 ⊂ y.1.2 := by
      intro x hx
      obtain ⟨y, hy, h⟩ := hmax x hx
      have hne : x ≠ y := by rintro rfl; exact h (Or.inl rfl)
      rcases hC hx hy hne with h' | h'
      · rcases h' with h' | h'
        · exact absurd h' hne
        · exact ⟨y, hy, h'.2⟩
      · exact absurd h' h
    obtain ⟨T, hT⟩ := exists_fun (R := fun a v => ∃ c ∈ C, c.1.1 a = some v) (by
      rintro a v v' ⟨c, hc, h⟩ ⟨c', hc', h'⟩
      obtain ⟨z, _, h1, h2⟩ := hdir c hc c' hc'
      have e1 := (hle' h1).1 a v h
      have e2 := (hle' h2).1 a v' h'
      rw [e1] at e2; exact Option.some.inj e2)
    have hTle : ∀ c ∈ C, Le T c.1.1 := fun c hc a v hv => (hT a v).2 ⟨c, hc, hv⟩
    have hTd : ∀ a ∈ dom T, ∃ c ∈ C, a ∈ dom c.1.1 := by
      intro a ha
      obtain ⟨v, hv⟩ := mem_dom.1 ha
      obtain ⟨c, hc, h⟩ := (hT a v).1 hv
      exact ⟨c, hc, mem_dom.2 ⟨v, h⟩⟩
    have hTa : ∀ a ∈ dom T, e < a := by
      intro a ha
      obtain ⟨c, _, h⟩ := hTd a ha
      exact c.2.above a h
    have hcard : Cardinal.mk C ≤ Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ l.card)) := by
      let f : C → Set {p | Below k l p} := fun c => {p | p.1 ∈ c.1.1.2}
      have hf : Function.Injective f := by
        intro x y hxy
        have h1 : x.1.1.2 = y.1.1.2 := by
          ext p
          constructor
          · intro hp
            have : (⟨p, x.1.2.sub hp⟩ : {p | Below k l p}) ∈ f x := hp
            rw [hxy] at this; exact this
          · intro hp
            have : (⟨p, y.1.2.sub hp⟩ : {p | Below k l p}) ∈ f y := hp
            rw [← hxy] at this; exact this
        by_contra hne
        have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
        rcases hC x.2 y.2 hne' with (h | h) | (h | h)
        · exact hne' h
        · exact h.2.ne h1
        · exact hne' h.symm
        · exact h.2.ne h1.symm
      refine (Cardinal.mk_le_of_injective hf).trans ?_
      rw [Cardinal.mk_set, Cardinal.lift_two_power]
      exact Cardinal.power_le_power_left two_ne_zero (count hl)
    have hTc : Cond k T := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a v hv
        obtain ⟨c, _, h⟩ := (hT a v).1 hv
        exact c.2.cond.maps a v h
      · intro a ha
        obtain ⟨c, _, h⟩ := hTd a ha
        exact c.2.cond.inacc a h
      · intro a ha b v hv hb
        obtain ⟨c, hc, h⟩ := hTd a ha
        obtain ⟨c', hc', h'⟩ := (hT b v).1 hv
        obtain ⟨z, _, h1, h2⟩ := hdir c hc c' hc'
        exact z.2.cond.closed a (dom_mono (hle' h1).1 h) b v ((hle' h2).1 b v h') hb
      · intro a ha
        obtain ⟨c, hc, h⟩ := hTd a ha
        obtain ⟨m, hm, ham⟩ := c.2.cond.inacc a h
        have hreg : (Cardinal.lift.{1} a.card).IsRegular := by
          rw [ham, Cardinal.card_ord]; exact hm.isRegular.lift
        have hs : Cardinal.mk C < Cardinal.lift.{1} a.card := by
          refine hcard.trans_lt (Cardinal.lift_lt.2 ?_)
          rw [ham, Cardinal.card_ord]
          have h3 := hbig.trans_lt (hTa a ha)
          rw [ham] at h3
          exact Cardinal.ord_lt_ord.1 h3
        have h4 := (Cardinal.card_iUnion_lt_iff_forall_of_isRegular
          (t := fun c : C => dom c.1.1.1 ∩ Iio a) hreg hs).2 (by
            rintro ⟨c', hc'⟩
            obtain ⟨z, _, h1, h2⟩ := hdir c hc c' hc'
            refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) (z.2.cond.small a (dom_mono (hle' h1).1 h))
            exact inter_subset_inter_left _ (dom_mono (hle' h2).1))
        refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) h4
        rintro b ⟨hb, hba⟩
        obtain ⟨c', hc', h'⟩ := hTd b hb
        exact mem_iUnion.2 ⟨⟨c', hc'⟩, h', hba⟩
    refine ⟨⟨(T, ⋃ c ∈ C, c.1.2), hTc, hTa, ?_, ?_⟩, ?_⟩
    · intro p hp
      simp only [mem_iUnion] at hp
      obtain ⟨c, _, h⟩ := hp
      exact c.2.sub h
    · intro p hp
      simp only [mem_iUnion] at hp
      obtain ⟨c, hc, h⟩ := hp
      obtain ⟨p', h1, h2, b, hb, h3⟩ := c.2.good p h
      refine ⟨p', h1, h2, b, hb, hD.mono _ _ ?_ ?_ ?_ _ _ h3⟩
      · exact glue_cond h1 (pt_cond c.2.cond hle he hl c.2.above) (pt_dom hle c.2.above) hl
      · exact glue_cond h1 (pt_cond hTc hle he hl hTa) (pt_dom hle hTa) hl
      · exact glue_mono (fun _ _ h => h) (pt_le (hTle c hc))
    · intro a ha
      right
      refine ⟨hTle a ha, ?_⟩
      obtain ⟨y, hy, h⟩ := hup a ha
      exact h.trans_subset (subset_biUnion_of_mem (u := fun c : A => c.1.2) hy)
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hchain htr
  refine ⟨m.1.1, m.2.cond, m.2.above, fun p hp => ?_⟩
  suffices hpm : p ∈ m.1.2 from m.2.good p hpm
  by_contra hpm
  have hptc := pt_cond m.2.cond hle he hl m.2.above
  have hptd := pt_dom hle m.2.above
  have hc0 := glue_cond hp hptc hptd hl
  obtain ⟨q, hq, hq0, b, hb, hqb⟩ := hD.dense _ hc0 l hlk
  have hql : q l = some e := hq0 l e (by simp [glue, pt])
  have hld : l ∈ dom q := mem_dom.2 ⟨e, hql⟩
  have hT'c : Cond k (high e q) := csub hq (high_le q)
  have hT'a : ∀ a ∈ dom (high e q), e < a := by
    intro a ha
    by_contra h
    simp [dom, high, h] at ha
  have hTT : Le (high e q) m.1.1 := by
    intro a v hv
    have h1 := m.2.above a (mem_dom.2 ⟨v, hv⟩)
    have h2 : l < a := hle.trans_lt h1
    have h3 := hq0 a v (by simp only [glue, h2.not_gt, if_false, pt, h2.ne', hv])
    simp only [high, h1, if_true, h3]
  have hglue : glue l (low l q) (pt l e (high e q)) = q := by
    funext a
    by_cases h1 : a < l
    · simp [glue, low, h1]
    · by_cases h2 : a = l
      · subst h2; simp [glue, pt, hql]
      · by_cases h3 : e < a
        · simp [glue, pt, high, h1, h2, h3]
        · simp only [glue, pt, high, h1, h2, h3, if_false]
          symm
          by_contra h4
          exact h3 (hq.closed a h4 l e hql (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)))
  let n : A := ⟨(high e q, insert p m.1.2), hT'c, hT'a, by
      intro x hx
      rcases hx with rfl | hx
      · exact hp
      · exact m.2.sub hx, by
      intro x hx
      rcases hx with rfl | hx
      · refine ⟨low l q, low_below hq hld, ?_, b, hb, ?_⟩
        · intro a v hv
          have h1 := (hp.2.1 a v hv).1
          simp only [low, h1, if_true]
          exact hq0 a v (by simp only [glue, h1, if_true, hv])
        · show D (glue l (low l q) (pt l e (high e q))) l b
          rw [hglue]; exact hqb
      · obtain ⟨p', h1, h2, b, hb, h3⟩ := m.2.good x hx
        refine ⟨p', h1, h2, b, hb, hD.mono _ _ ?_ ?_ ?_ _ _ h3⟩
        · exact glue_cond h1 hptc hptd hl
        · exact glue_cond h1 (pt_cond hT'c hle he hl hT'a) (pt_dom hle hT'a) hl
        · exact glue_mono (fun _ _ h => h) (pt_le hTT)⟩
  have h1 : r m n := Or.inr ⟨hTT, (ssubset_insert hpm)⟩
  rcases hm n h1 with h2 | h2
  · exact hpm (by rw [← h2]; exact mem_insert _ _)
  · exact hpm (h2.2.subset (mem_insert _ _))

theorem main :
    ∀ k : Ordinal.{0}, Inacc k → ∀ D, Name k D →
      ∀ g0 : Ordinal.{0} → Ordinal.{0}, (∀ a < k, g0 a < k) →
      ∃ h : Ordinal.{0} → Ordinal.{0}, (∀ a < k, h a < k) ∧
        ∀ l < k, Inacc l → ∃ t, Cond k t ∧ (∀ a ∈ dom t, l ≤ a) ∧ (∃ d, g0 l ≤ d ∧ t l = some d) ∧
          ∀ p, Below k l p → Cond k (glue l p t) ∧ Le (glue l p t) p ∧ Le (glue l p t) t ∧
            -- the union of p and t forces that the value of the name at l is at most h(l)
            ∀ q, Cond k q → Le q (glue l p t) → ∃ r, Cond k r ∧ Le r q ∧ ∃ b ≤ h l, D r l b := by
  classical
  intro k hk D hD g0 hg0
  have step : ∀ l, ∃ c, c < k ∧ (l < k → Inacc l → ∃ t, Cond k t ∧ (∀ a ∈ dom t, l ≤ a) ∧ (∃ d, g0 l ≤ d ∧ t l = some d) ∧
      ∀ p, Below k l p → Cond k (glue l p t) ∧ Le (glue l p t) p ∧ Le (glue l p t) t ∧
        ∀ q, Cond k q → Le q (glue l p t) → ∃ r, Cond k r ∧ Le r q ∧ ∃ b ≤ c, D r l b) := by
    intro l
    obtain ⟨m, hm, hkm⟩ := id hk
    by_cases hlk : l < k ∧ Inacc l
    swap
    · refine ⟨0, ?_, fun h1 h2 => absurd ⟨h1, h2⟩ hlk⟩
      rw [hkm, Cardinal.lt_ord]; simpa using hm.pos
    obtain ⟨hlk, hl⟩ := hlk
    have hlm : l.card < m := by rw [hkm] at hlk; exact Cardinal.lt_ord.1 hlk
    have hp1 : 2 ^ l.card < m := hm.isStrongLimit.two_power_lt hlm
    have hp2 : (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ l.card) < m := hm.isStrongLimit.two_power_lt hp1
    let e : Or := max (max ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ l.card)).ord l) (g0 l)
    have he : e < k := by
      refine max_lt (max_lt ?_ hlk) (hg0 l hlk)
      rw [hkm]; exact Cardinal.ord_lt_ord.2 hp2
    have hle : l ≤ e := (le_max_right _ _).trans (le_max_left _ _)
    obtain ⟨T, hT, hTa, hgood⟩ := tail hD hl hle he ((le_max_left _ _).trans (le_max_left _ _))
    choose! f h1 h2 b hb h3 using hgood
    let s : Set Or := b '' {p | Below k l p}
    have hs : ∀ x ∈ s, x < k := by
      rintro x ⟨p, hp, rfl⟩; exact hb p hp
    have hsc : sSup s < k := by
      refine Ordinal.sSup_lt_of_lt_cof ?_ hs
      refine (Cardinal.mk_image_le.trans (count hl)).trans_lt ?_
      rw [← Ordinal.lift_cof, hkm, hm.isRegular.cof_ord, Cardinal.lift_lt]
      exact hp1
    have hptc := pt_cond hT hle he hl hTa
    have hptd := pt_dom hle hTa
    refine ⟨sSup s, hsc, fun _ _ => ⟨pt l e T, hptc, hptd, ⟨e, le_max_right _ _, by simp [pt]⟩, fun p hp => ?_⟩⟩
    refine ⟨glue_cond hp hptc hptd hl, ?_, ?_, ?_⟩
    · intro a v hv
      have h4 := (hp.2.1 a v hv).1
      simp only [glue, h4, if_true, hv]
    · intro a v hv
      have h4 := hptd a (mem_dom.2 ⟨v, hv⟩)
      simp only [glue, h4.not_gt, if_false, hv]
    intro q hq hqp
    have hql : q l = some e := hqp l e (by simp [glue, pt])
    have hld : l ∈ dom q := mem_dom.2 ⟨e, hql⟩
    have hlow := low_below hq hld
    let u : PF := fun a => if a < l then none else q a
    have huq : Le q u := by
      intro a v hv
      by_cases h : a < l
      · simp [u, h] at hv
      · simpa [u, h] using hv
    have hud : ∀ a ∈ dom u, l ≤ a := by
      intro a ha
      by_contra h
      have h := not_le.1 h
      obtain ⟨v, hv⟩ := mem_dom.1 ha
      simp [u, h] at hv
    have hpu : Le u (pt l e T) := by
      intro a v hv
      have h4 := hptd a (mem_dom.2 ⟨v, hv⟩)
      simp only [u, h4.not_gt, if_false]
      exact hqp a v (by simp only [glue, h4.not_gt, if_false, hv])
    have hrc := glue_cond (h1 _ hlow) (csub hq huq) hud hl
    refine ⟨glue l (f (low l q)) u, hrc, ?_, b (low l q), ?_, ?_⟩
    · intro a v hv
      by_cases h : a < l
      · simp only [glue, h, if_true]
        exact h2 _ hlow a v (by simp only [low, h, if_true, hv])
      · simp only [glue, h, if_false, u, hv]
    · exact le_csSup ⟨k, fun x hx => (hs x hx).le⟩ ⟨_, hlow, rfl⟩
    · exact hD.mono _ _ (glue_cond (h1 _ hlow) hptc hptd hl) hrc (glue_mono (fun _ _ h => h) hpu) _ _ (h3 _ hlow)
  choose h hh1 hh2 using step
  exact ⟨h, fun a _ => hh1 a, hh2⟩

end OMA.P_mo_287871

theorem OMA.solution : type_of% @OMA.S_mo_287871.main := by
  exact OMA.P_mo_287871.main
