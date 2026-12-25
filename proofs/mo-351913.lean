import OMAStatements.S_mo_351913

open OMA.S_mo_351913 Cardinal

universe u

theorem bdd_of_lt {I : Type u} [LinearOrder I] {k : Cardinal.{u}} (hc : Order.cof I = k) (S : Set I)
    (hS : #S < k) : ∃ b, ∀ s ∈ S, s < b := by
  by_contra h
  push Not at h
  exact absurd (Order.cof_le (s := S) fun x => h x) (not_le.2 (hc ▸ hS))

theorem bdd_fin {I : Type u} [LinearOrder I] [NoMaxOrder I] [Nonempty I] (S : Finset I) :
    ∃ b, ∀ s ∈ S, s < b := by
  obtain ⟨m, hm⟩ := S.exists_le
  obtain ⟨b, hb⟩ := exists_gt m
  exact ⟨b, fun s hs => (hm s hs).trans_lt hb⟩

theorem cond_sub {I : Type u} [LinearOrder I] {p q : Finset (I × ℕ × I)} (h : p ⊆ q) (hq : q ∈ Cond I) :
    p ∈ Cond I :=
  ⟨fun x hx => hq.1 x (h hx), fun x hx y hy => hq.2 x (h hx) y (h hy)⟩

theorem cond_ins {I : Type u} [LinearOrder I] [DecidableEq I] {p : Finset (I × ℕ × I)} (hp : p ∈ Cond I)
    (a : I) (n : ℕ) (b : I) (hb : b < a) (hn : ∀ x ∈ p, x.1 = a → x.2.1 = n → False) :
    insert (a, n, b) p ∈ Cond I := by
  constructor
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hb
    · exact hp.1 x hx
  · intro x hx y hy h1 h2
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · rfl
      · exact (hn y hy h1.symm h2.symm).elim
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact (hn x hx h1 h2).elim
      · exact hp.2 x hx y hy h1 h2

theorem stage_card {I : Type u} [LinearOrder I] {k : Cardinal.{u}} (hk : ℵ₀ < k)
    (hI : ∀ a : I, #(Set.Iio a) < k) (a : I) : #(Stage a) < k := by
  classical
  let A := Set.Iio a × ℕ × Set.Iio a
  let f : List A → Finset (I × ℕ × I) := fun l => (l.map fun x => (x.1.1, x.2.1, x.2.2.1)).toFinset
  have h1 : Stage a ⊆ Set.range f := by
    intro p hp
    have h2 : ∀ x ∈ p.toList, ∃ y : A, (y.1.1, y.2.1, y.2.2.1) = x := by
      intro x hx
      have hx := Finset.mem_toList.1 hx
      exact ⟨(⟨x.1, hp.2 x hx⟩, x.2.1, ⟨x.2.2, (hp.1.1 x hx).trans (hp.2 x hx)⟩), rfl⟩
    obtain ⟨l, hl⟩ : ∃ l : List A, (l.map fun x => (x.1.1, x.2.1, x.2.2.1)) = p.toList := by
      generalize p.toList = l at h2
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons x l ih =>
        obtain ⟨y, hy⟩ := h2 x (List.mem_cons_self ..)
        obtain ⟨l', hl'⟩ := ih fun z hz => h2 z (List.mem_cons_of_mem _ hz)
        exact ⟨y :: l', by simp only [List.map_cons, hl', hy]⟩
    refine ⟨l, ?_⟩
    show (l.map _).toFinset = p
    rw [hl, Finset.toList_toFinset]
  refine (Cardinal.mk_le_mk_of_subset h1).trans_lt (Cardinal.mk_range_le.trans_lt ?_)
  refine (Cardinal.mk_list_le_max _).trans_lt (max_lt hk ?_)
  have h3 : #A = #(Set.Iio a) * (ℵ₀ * #(Set.Iio a)) := by
    simp [A, Cardinal.mk_prod]
  rw [h3]
  exact Cardinal.mul_lt_of_lt hk.le (hI a) (Cardinal.mul_lt_of_lt hk.le hk (hI a))

theorem capture {I : Type u} [LinearOrder I] [DecidableEq I] [WellFoundedLT I] [NoMaxOrder I] [Nonempty I]
    {k : Cardinal.{u}} (hk : ℵ₀ < k) (hI : ∀ a : I, #(Set.Iio a) < k) (hc : Order.cof I = k)
    (r : ℕ → Bool → Set (Finset (I × ℕ × I))) (hr : IsRealName (Cond I) r) :
    ∃ (a : I) (s : _), IsRealName (Stage a) s ∧ ForcedEq r s := by
  choose! q hq hb using hr.dense
  have hst : ∀ p ∈ Cond I, ∃ a, p ∈ Stage a := by
    intro p hp
    obtain ⟨b, hb⟩ := bdd_fin (p.image Prod.fst)
    exact ⟨b, hp, fun x hx => hb _ (Finset.mem_image_of_mem _ hx)⟩
  choose! ht hht using hst
  have hqc : ∀ n, ∀ p ∈ Cond I, q n p ∈ Cond I := fun n p hp => by
    obtain ⟨b, h⟩ := hb n p hp
    exact hr.sub _ _ h
  have hG : ∀ a : I, ∃ a', a ≤ a' ∧ ∀ n, ∀ p ∈ Stage a, q n p ∈ Stage a' := by
    intro a
    obtain ⟨b, hb⟩ := bdd_of_lt hc (Set.range fun x : ℕ × Stage a => ht (q x.1 x.2.1)) (by
      have h1 : #(Set.range fun x : ℕ × Stage a => ht (q x.1 x.2.1)) ≤ #(ℕ × Stage a) :=
        Cardinal.mk_range_le
      refine h1.trans_lt ?_
      have h2 : #(ℕ × Stage a) = ℵ₀ * #(Stage a) := by simp [Cardinal.mk_prod]
      rw [h2]
      exact Cardinal.mul_lt_of_lt hk.le hk (stage_card hk hI a))
    refine ⟨max a b, le_max_left _ _, fun n p hp => ⟨hqc n p hp.1, fun x hx => ?_⟩⟩
    exact ((hht _ (hqc n p hp.1)).2 x hx).trans
      ((hb _ ⟨(n, ⟨p, hp⟩), rfl⟩).trans_le (le_max_right _ _))
  choose G hG1 hG2 using hG
  let x0 : I := Classical.arbitrary I
  let c : ℕ → I := fun n => G^[n] x0
  have hcs : ∀ n, c (n + 1) = G (c n) := fun n => Function.iterate_succ_apply' G n x0
  have hcm : Monotone c := monotone_nat_of_le_succ fun n => by rw [hcs]; exact hG1 _
  obtain ⟨b, hb'⟩ := bdd_of_lt hc (Set.range c) (lt_of_le_of_lt (by
    have := Cardinal.mk_range_le_lift (f := c)
    simpa using this) hk)
  let U : Set I := {x | ∀ n, c n ≤ x}
  have hU : U.Nonempty := ⟨b, fun n => (hb' _ ⟨n, rfl⟩).le⟩
  let α : I := wellFounded_lt.min U hU
  have hα : ∀ n, c n ≤ α := wellFounded_lt.min_mem U hU
  have hα' : ∀ x < α, ∃ n, x < c n := by
    intro x hx
    by_contra hcon
    push Not at hcon
    exact wellFounded_lt.not_lt_min U hcon hx
  have hstage : ∀ p ∈ Stage α, ∃ n, p ∈ Stage (c n) := by
    intro p hp
    choose! m hm using hα'
    refine ⟨p.sup fun x => m x.1, hp.1, fun x hx => ?_⟩
    exact (hm _ (hp.2 x hx)).trans_le (hcm (Finset.le_sup (f := fun x => m x.1) hx))
  have hqα : ∀ n, ∀ p ∈ Stage α, q n p ∈ Stage α := by
    intro n p hp
    obtain ⟨m, hm⟩ := hstage p hp
    have h1 := hG2 _ n p hm
    exact ⟨h1.1, fun x hx => (h1.2 x hx).trans_le ((hcs m) ▸ hα (m + 1))⟩
  refine ⟨α, fun n b => {t | t ∈ Stage α ∧ ∃ t0 ∈ r n b, t0 ⊆ t}, ⟨fun n b t ht => ht.1, ?_, ?_, ?_⟩, ?_⟩
  · rintro n b p ⟨-, t0, h1, h2⟩ p' hp' hpp
    exact ⟨hp', t0, h1, h2.trans hpp⟩
  · intro n p hp
    obtain ⟨b, h⟩ := hb n p hp.1
    exact ⟨q n p, hq n p hp.1, b, hqα n p hp, _, h, subset_rfl⟩
  · rintro n b b' p ⟨-, t, h1, h2⟩ p' ⟨-, t', h3, h4⟩ hpp
    exact hr.coherent n b b' t h1 t' h3 (cond_sub (Finset.union_subset_union h2 h4) hpp)
  · rintro n b b' p hp p' ⟨-, t', h3, h4⟩ hpp
    exact hr.coherent n b b' p hp t' h3 (cond_sub (Finset.union_subset_union subset_rfl h4) hpp)

theorem escape {I : Type u} [LinearOrder I] [DecidableEq I] [NoMaxOrder I] [Nonempty I]
    (m z0 z1 : I) (h01 : z0 < z1) (h1m : z1 < m) (σ : I → I) (hσ : ∀ i, m < σ i)
    (hσ' : ∀ b, ∃ i < m, b < σ i) :
    ∃ r, IsRealName (Cond I) r ∧ ∀ (a : I) (s : _), IsRealName (Stage a) s → ForcedNe r s := by
  classical
  refine ⟨fun n b => {q | q ∈ Cond I ∧ ∃ i, (m, n, i) ∈ q ∧ ∃ x, (σ i, 0, x) ∈ q ∧ b = decide (x = z0)},
    ⟨fun n b q hq => hq.1, ?_, ?_, ?_⟩, ?_⟩
  · rintro n b p ⟨-, i, h1, x, h2, h3⟩ q hq hpq
    exact ⟨hq, i, hpq h1, x, hpq h2, h3⟩
  · intro n p hp
    obtain ⟨p1, hp1, hpp1, i, hi⟩ : ∃ p1 ∈ Cond I, p ⊆ p1 ∧ ∃ i, (m, n, i) ∈ p1 := by
      by_cases h : ∃ i, (m, n, i) ∈ p
      · exact ⟨p, hp, subset_rfl, h⟩
      · refine ⟨insert (m, n, z0) p, cond_ins hp m n z0 (h01.trans h1m) ?_, Finset.subset_insert _ _,
          z0, Finset.mem_insert_self _ _⟩
        rintro ⟨x1, x2, x3⟩ hx rfl rfl
        exact h ⟨x3, hx⟩
    by_cases h : ∃ x, (σ i, 0, x) ∈ p1
    · obtain ⟨x, hx⟩ := h
      exact ⟨p1, hpp1, _, hp1, i, hi, x, hx, rfl⟩
    · refine ⟨insert (σ i, 0, z0) p1, hpp1.trans (Finset.subset_insert _ _), _,
        cond_ins hp1 _ _ z0 ((h01.trans h1m).trans (hσ i)) ?_, i, Finset.mem_insert_of_mem hi, z0,
        Finset.mem_insert_self _ _, rfl⟩
      rintro ⟨x1, x2, x3⟩ hx rfl rfl
      exact h ⟨x3, hx⟩
  · rintro n b b' p ⟨-, i, h1, x, h2, rfl⟩ q ⟨-, i', h1', x', h2', rfl⟩ hpq
    have e1 : i = i' := hpq.2 _ (Finset.mem_union_left _ h1) _ (Finset.mem_union_right _ h1') rfl rfl
    subst e1
    have e2 : x = x' := hpq.2 _ (Finset.mem_union_left _ h2) _ (Finset.mem_union_right _ h2') rfl rfl
    rw [e2]
  · intro a s hs p hp
    obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ p, x.2.1 ≠ n := by
      obtain ⟨n, hn⟩ := bdd_fin (p.image fun x => x.2.1)
      exact ⟨n, fun x hx => (hn _ (Finset.mem_image_of_mem (fun x => x.2.1) hx)).ne⟩
    obtain ⟨B, hB⟩ := bdd_fin (insert a (p.image Prod.fst))
    obtain ⟨i, him, hi⟩ := hσ' B
    have hp1 : insert (m, n, i) p ∈ Cond I := cond_ins hp m n i him fun x hx _ h => hn x hx h
    set p1 := insert (m, n, i) p with hp1d
    have hflt : p1.filter (fun x => x.1 < a) ∈ Stage a :=
      ⟨cond_sub (Finset.filter_subset _ _) hp1, fun x hx => (Finset.mem_filter.1 hx).2⟩
    obtain ⟨t, ht1, b, ht2⟩ := hs.dense n _ hflt
    have htS := hs.sub _ _ ht2
    have hu : p1 ∪ t ∈ Cond I := by
      constructor
      · intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact hp1.1 x hx
        · exact htS.1.1 x hx
      · intro x hx y hy hxy
        rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
        · exact hp1.2 x hx y hy hxy
        · exact htS.1.2 x (ht1 (Finset.mem_filter.2 ⟨hx, hxy ▸ htS.2 y hy⟩)) y hy hxy
        · exact htS.1.2 x hx y (ht1 (Finset.mem_filter.2 ⟨hy, hxy ▸ htS.2 x hx⟩)) hxy
        · exact htS.1.2 x hx y hy hxy
    have hfresh : ∀ x ∈ p1 ∪ t, x.1 = σ i → x.2.1 = 0 → False := by
      intro x hx h1 _
      rcases Finset.mem_union.1 hx with hx | hx
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact (hσ i).ne h1
        · exact ((hB _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))).trans hi).ne h1
      · exact ((htS.2 x hx).trans ((hB a (Finset.mem_insert_self _ _)).trans hi)).ne h1
    obtain ⟨x, hx1, hx2⟩ : ∃ x, x < m ∧ (!b) = decide (x = z0) := by
      cases b
      · exact ⟨z0, h01.trans h1m, by simp⟩
      · exact ⟨z1, h1m, by simp [h01.ne']⟩
    have hq := cond_ins hu (σ i) 0 x (hx1.trans (hσ i)) hfresh
    refine ⟨_, hq, ?_, n, !b, ⟨hq, i, ?_, x, Finset.mem_insert_self _ _, hx2⟩, t, ?_, ?_⟩
    · exact ((Finset.subset_insert _ _).trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    · rw [Bool.not_not]; exact ht2
    · exact Finset.subset_union_right.trans (Finset.subset_insert _ _)

theorem OMA.solution : type_of% @OMA.S_mo_351913.main := by
  intro k hk _
  have hne : Nonempty k.ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_toType, Cardinal.card_ord]
    exact (Cardinal.aleph0_pos.trans hk).ne'
  have hnm : NoMaxOrder k.ord.ToType := Cardinal.noMaxOrder hk.le
  refine ⟨fun hreg r hr => ?_, fun hreg => ?_⟩
  · refine capture hk (fun a => ?_) ?_ r hr
    · have h1 := Ordinal.typein_lt_type (· < · : k.ord.ToType → k.ord.ToType → Prop) a
      rw [Ordinal.type_toType, Cardinal.lt_ord, Ordinal.card_typein] at h1
      exact h1
    · rw [Ordinal.cof_toType]
      exact hreg.cof_ord
  · have hcof : Order.cof k.ord.ToType < k := by
      rw [Ordinal.cof_toType]
      by_contra h
      exact hreg ⟨hk.le, not_lt.1 h⟩
    obtain ⟨S, hS, hSc⟩ := Order.exists_cof_eq k.ord.ToType
    obtain ⟨m, hm⟩ := Ordinal.typein_surj (· < · : k.ord.ToType → k.ord.ToType → Prop)
      (o := (max #S ℵ₀).ord) (by
        rw [Ordinal.type_toType, Cardinal.ord_lt_ord]
        exact max_lt (hSc ▸ hcof) hk)
    have hm' : #(Set.Iio m) = max #S ℵ₀ := by
      have h1 := Ordinal.card_typein (r := (· < · : k.ord.ToType → k.ord.ToType → Prop)) m
      rw [hm, Cardinal.card_ord] at h1
      exact h1.symm
    have hinf : (Set.Iio m).Infinite := by
      rw [← Set.infinite_coe_iff, Cardinal.infinite_iff, hm']
      exact le_max_right _ _
    obtain ⟨z0, z1, h01, hz1⟩ : ∃ z0 z1, z0 < z1 ∧ z1 < m := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hinf.nontrivial
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨x, y, h, hy⟩
      · exact ⟨y, x, h, hx⟩
    obtain ⟨f⟩ : Nonempty (S ↪ Set.Iio m) := by
      rw [← Cardinal.le_def, hm']
      exact le_max_left _ _
    obtain ⟨d, hd⟩ := exists_gt m
    classical
    let σ : k.ord.ToType → k.ord.ToType := fun i =>
      if h : ∃ s : S, (f s : k.ord.ToType) = i ∧ m < s then (h.choose : k.ord.ToType) else d
    refine escape m z0 z1 h01 hz1 σ (fun i => ?_) (fun b => ?_)
    · by_cases h : ∃ s : S, (f s : k.ord.ToType) = i ∧ m < s
      · simp only [σ, dif_pos h]
        exact h.choose_spec.2
      · simp only [σ, dif_neg h]
        exact hd
    · obtain ⟨b', hb'⟩ := exists_gt (max b m)
      obtain ⟨s, hs, hbs⟩ := hS b'
      have hbs' := hb'.trans_le hbs
      have h : ∃ t : S, (f t : k.ord.ToType) = f ⟨s, hs⟩ ∧ m < t :=
        ⟨⟨s, hs⟩, rfl, (le_max_right _ _).trans_lt hbs'⟩
      refine ⟨f ⟨s, hs⟩, (f ⟨s, hs⟩).2, ?_⟩
      simp only [σ, dif_pos h]
      have h2 : h.choose = ⟨s, hs⟩ := f.injective (Subtype.ext h.choose_spec.1)
      rw [h2]
      exact (le_max_left _ _).trans_lt hbs'
