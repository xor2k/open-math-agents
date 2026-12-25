import OMAStatements.S_mo_74695

open OMA.S_mo_74695 Cardinal

universe u

theorem part2 (k l : Cardinal.{u}) (h : k ≤ 2 ^ l) : ∃ (V : Type u) (T : Set (Set (V × Bool))),
    #V = l ∧ (∀ c ∈ T, #c = l) ∧ SmallSat k T ∧ ¬ Sat T := by
  classical
  let V := l.out
  have hV : #V = l := Cardinal.mk_out l
  let C : (V → Bool) → Set (V × Bool) := fun r => Set.range fun x => (x, !r x)
  have hC : ∀ v r, Holds v (C r) ↔ v ≠ r := by
    intro v r
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩ rfl
      simp at hx
    · intro hne
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
      refine ⟨_, ⟨x, rfl⟩, ?_⟩
      revert hx
      show v x ≠ r x → v x = !r x
      cases v x <;> cases r x <;> simp
  refine ⟨V, Set.range C, hV, ?_, ?_, ?_⟩
  · rintro _ ⟨r, rfl⟩
    rw [← hV]
    exact Cardinal.mk_range_eq _ fun x y hxy => (Prod.ext_iff.1 hxy).1
  · intro T' hT' hk
    have hinj : Function.Injective C := by
      intro r s hrs
      by_contra hne
      have h1 := (hC r s).2 hne
      rw [← hrs] at h1
      exact (hC r r).1 h1 rfl
    have hex : ∃ r, C r ∉ T' := by
      by_contra hcon
      push Not at hcon
      have h1 : #(V → Bool) ≤ #T' :=
        Cardinal.mk_le_of_injective (f := fun r => (⟨C r, hcon r⟩ : T'))
          fun r s hrs => hinj (Subtype.ext_iff.1 hrs)
      have h2 : #(V → Bool) = 2 ^ l := by simp [hV]
      exact absurd (h2 ▸ h1) (not_le.2 (hk.trans_le h))
    obtain ⟨r, hr⟩ := hex
    refine ⟨r, fun c hc => ?_⟩
    obtain ⟨s, rfl⟩ := hT' hc
    refine (hC r s).2 ?_
    rintro rfl
    exact hr hc
  · rintro ⟨v, hv⟩
    exact (hC v v).1 (hv _ ⟨v, rfl⟩) rfl

theorem small_union74695 {k : Cardinal.{u}} (hk : k.IsRegular) {L I : Type u} (f : I → Set L)
    (hI : #I < k) (hf : ∀ i, #(f i) < k) : #(⋃ i, f i : Set L) < k :=
  (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hk hI).2 hf

theorem cc_tp {k : Cardinal.{u}} (hk : k.IsRegular) (H : ClauseCompact k) : TP k := by
  classical
  rintro L d hd ⟨C, ⟨hC1, hC2, -⟩, hthin⟩
  let W := L ⊕ (Set L × Set L)
  let A : Set L → Set (W × Bool) := fun c => (fun e => (Sum.inr (c, e), true)) '' traces k d c
  let B : Set L → Set L → L → Set (W × Bool) := fun c e i =>
    {(Sum.inr (c, e), false), (Sum.inl i, decide (i ∈ e))}
  let T : Set (Set (W × Bool)) := {t | ∃ c ∈ C, t = A c ∨ ∃ e, ∃ i ∈ c, t = B c e i}
  have hinf : ℵ₀ ≤ k := hk.aleph0_le
  obtain ⟨v, hv⟩ := H W T
    (by
      rintro t ⟨c, hc, rfl | ⟨e, i, -, rfl⟩⟩
      · exact Cardinal.mk_image_le.trans_lt (hthin c hc)
      · refine lt_of_lt_of_le ?_ hinf
        exact Cardinal.lt_aleph0_iff_set_finite.2 (Set.toFinite _))
    (by
      intro T' hT' hs
      choose c hc hct using fun t : T' => hT' t.2
      let a := ⋃ t, c t
      have ha : #a < k := small_union74695 hk c hs fun t => hC1 _ (hc t)
      refine ⟨Sum.elim (fun i => decide (i ∈ d a)) fun p => decide (d a ∩ p.1 = p.2), ?_⟩
      intro t ht
      have hsub : c ⟨t, ht⟩ ⊆ a := Set.subset_iUnion c ⟨t, ht⟩
      rcases hct ⟨t, ht⟩ with h | ⟨e, i, hi, h⟩
      · have h : t = _ := h
        rw [h]
        exact ⟨_, ⟨d a ∩ c ⟨t, ht⟩, ⟨a, ha, hsub, rfl⟩, rfl⟩, by simp⟩
      · have h : t = _ := h
        rw [h]
        by_cases he : d a ∩ c ⟨t, ht⟩ = e
        · refine ⟨_, Or.inr rfl, ?_⟩
          have : i ∈ e ↔ i ∈ d a := by
            rw [← he]
            exact ⟨fun h => h.1, fun h => ⟨h, hi⟩⟩
          simp [this]
        · exact ⟨_, Or.inl rfl, by simp [he]⟩)
  refine ⟨{i | v (Sum.inl i) = true}, fun c hc => ?_⟩
  obtain ⟨c', hc', hcc⟩ := hC2 c hc
  obtain ⟨_, ⟨e, ⟨a, ha, hca, rfl⟩, rfl⟩, hve⟩ := hv (A c') ⟨c', hc', Or.inl rfl⟩
  have hve : v (Sum.inr (c', d a ∩ c')) = true := hve
  refine ⟨a, ha, hcc.trans hca, ?_⟩
  ext i
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    obtain ⟨l, hl | hl, h3⟩ := hv (B c' (d a ∩ c') i) ⟨c', hc', Or.inr ⟨_, i, hcc h2, rfl⟩⟩
    · subst hl
      have h3 : v (Sum.inr (c', d a ∩ c')) = false := h3
      rw [hve] at h3
      cases h3
    · have hl : l = _ := hl
      subst hl
      have h1 : v (Sum.inl i) = true := h1
      have h4 := h3.symm.trans h1
      simp only [decide_eq_true_eq] at h4
      exact h4.1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    obtain ⟨l, hl | hl, h3⟩ := hv (B c' (d a ∩ c') i) ⟨c', hc', Or.inr ⟨_, i, hcc h2, rfl⟩⟩
    · subst hl
      have h3 : v (Sum.inr (c', d a ∩ c')) = false := h3
      rw [hve] at h3
      cases h3
    · have hl : l = _ := hl
      subst hl
      refine Eq.trans h3 ?_
      simp only [decide_eq_true_eq]
      exact ⟨h1, hcc h2⟩

theorem tp_cc {k : Cardinal.{u}} (hk : k.IsRegular) (hs : ∀ l < k, 2 ^ l < k) (H : TP k) :
    ClauseCompact k := by
  classical
  intro V T hT hsat
  have hinf : ℵ₀ ≤ k := hk.aleph0_le
  let L := V ⊕ Set (V × Bool)
  have h1 : ∀ a : Set L, #a < k → ∃ v : V → Bool, ∀ t ∈ T, Sum.inr t ∈ a → Holds v t := by
    intro a ha
    obtain ⟨v, hv⟩ := hsat {t | t ∈ T ∧ Sum.inr t ∈ a} (fun t ht => ht.1) (by
      refine lt_of_le_of_lt ?_ ha
      exact Cardinal.mk_le_of_injective (f := fun t => (⟨Sum.inr t.1, t.2.2⟩ : a))
        fun s t hst => Subtype.ext (Sum.inr_injective (Subtype.ext_iff.1 hst)))
    exact ⟨v, fun t ht hta => hv t ⟨ht, hta⟩⟩
  choose! w hw using h1
  let d : Set L → Set L := fun a => {x | x ∈ a ∧ ∃ y, x = Sum.inl y ∧ w a y = true}
  obtain ⟨b, hb⟩ := H L d (fun a _ x hx => hx.1) ⟨{c | #c < k}, ⟨fun c hc => hc,
      fun a ha => ⟨a, ha, subset_rfl⟩, fun S hS _ _ hSk => by
        show #(⋃₀ S) < k
        rw [Set.sUnion_eq_iUnion]
        exact small_union74695 hk _ hSk fun s => hS s.2⟩, fun c hc => by
      refine lt_of_le_of_lt ?_ (hs _ hc)
      rw [← Cardinal.mk_powerset]
      refine Cardinal.mk_le_mk_of_subset ?_
      rintro e ⟨a, -, -, rfl⟩
      exact Set.inter_subset_right⟩
  refine ⟨fun x => decide (Sum.inl x ∈ b), fun t ht => ?_⟩
  let c : Set L := insert (Sum.inr t) ((fun l : V × Bool => (Sum.inl l.1 : L)) '' t)
  have hc : #c < k := by
    refine Cardinal.mk_insert_le.trans_lt ?_
    exact Cardinal.add_lt_of_lt hinf (Cardinal.mk_image_le.trans_lt (hT t ht))
      (Cardinal.one_lt_aleph0.trans_le hinf)
  obtain ⟨a, ha, hca, hba⟩ := hb c hc
  obtain ⟨l, hl, hwl⟩ := hw a ha t ht (hca (Set.mem_insert _ _))
  refine ⟨l, hl, ?_⟩
  have hlc : (Sum.inl l.1 : L) ∈ c := Set.mem_insert_of_mem _ ⟨l, hl, rfl⟩
  have hiff : (Sum.inl l.1 : L) ∈ b ↔ w a l.1 = true := by
    have h2 : (Sum.inl l.1 : L) ∈ b ∩ c ↔ (Sum.inl l.1 : L) ∈ d a ∩ c := by rw [hba]
    constructor
    · intro h
      obtain ⟨⟨-, y, hy, hwy⟩, -⟩ := h2.1 ⟨h, hlc⟩
      rwa [Sum.inl_injective hy]
    · intro h
      exact (h2.2 ⟨⟨hca hlc, l.1, rfl, h⟩, hlc⟩).1
  show decide _ = _
  rw [← hwl]
  cases h3 : w a l.1
  · exact decide_eq_false fun h => by rw [hiff, h3] at h; cases h
  · exact decide_eq_true (hiff.2 h3)

theorem gen_iff (P : Type u) [PartialOrder P] (DD : Set (Set P)) :
    Sat (genTheory P DD) ↔ ∃ G, IsFilt G ∧ ∀ D ∈ DD, (G ∩ D).Nonempty := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨{p | v p = true}, ⟨?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨l, hl, h⟩ := hv _ (Or.inl (Or.inl (Or.inl rfl)))
      exact ⟨l.1, h.trans hl⟩
    · intro p hp q hpq
      have hp : v p = true := hp
      obtain ⟨l, hl | hl, h⟩ := hv _ (Or.inl (Or.inl (Or.inr ⟨p, q, hpq, rfl⟩)))
      · subst hl
        have h : v p = false := h
        rw [hp] at h; cases h
      · have hl : l = _ := hl
        subst hl
        exact h
    · intro p hp q hq
      have hp : v p = true := hp
      have hq : v q = true := hq
      obtain ⟨l, (hl | hl) | ⟨h1, h2, h3⟩, h⟩ := hv _ (Or.inl (Or.inr ⟨p, q, rfl⟩))
      · subst hl
        have h : v p = false := h
        rw [hp] at h; cases h
      · have hl : l = _ := hl
        subst hl
        have h : v q = false := h
        rw [hq] at h; cases h
      · exact ⟨l.1, h.trans h3, h1, h2⟩
    · intro D hD
      obtain ⟨l, ⟨h1, h2⟩, h⟩ := hv _ (Or.inr ⟨D, hD, rfl⟩)
      exact ⟨l.1, h.trans h2, h1⟩
  · rintro ⟨G, ⟨⟨g, hg⟩, h2, h3⟩, h4⟩
    refine ⟨fun p => decide (p ∈ G), ?_⟩
    rintro c (((rfl | ⟨p, q, hpq, rfl⟩) | ⟨p, q, rfl⟩) | ⟨D, hD, rfl⟩)
    · exact ⟨(g, true), rfl, decide_eq_true hg⟩
    · by_cases hp : p ∈ G
      · exact ⟨(q, true), Or.inr rfl, decide_eq_true (h2 p hp q hpq)⟩
      · exact ⟨(p, false), Or.inl rfl, decide_eq_false hp⟩
    · by_cases hp : p ∈ G
      · by_cases hq : q ∈ G
        · obtain ⟨r, hr, h5, h6⟩ := h3 p hp q hq
          exact ⟨(r, true), Or.inr ⟨h5, h6, rfl⟩, decide_eq_true hr⟩
        · exact ⟨(q, false), Or.inl (Or.inr rfl), decide_eq_false hq⟩
      · exact ⟨(p, false), Or.inl (Or.inl rfl), decide_eq_false hp⟩
    · obtain ⟨p, hp, hpD⟩ := h4 D hD
      exact ⟨(p, true), ⟨hpD, rfl⟩, decide_eq_true hp⟩

theorem gen_unsat (P : Type u) [PartialOrder P] (h : Atomless P) :
    ¬ Sat (genTheory P {D | IsDense D}) := by
  rw [gen_iff]
  rintro ⟨G, ⟨-, -, h3⟩, h4⟩
  obtain ⟨p, hp, hpG⟩ := h4 Gᶜ (by
    intro p
    obtain ⟨q, r, hq, hr, hqr⟩ := h p
    by_cases hqG : q ∈ G
    · refine ⟨r, fun hrG => ?_, hr⟩
      obtain ⟨s, -, h5, h6⟩ := h3 q hqG r hrG
      exact hqr ⟨s, h5, h6⟩
    · exact ⟨q, hqG, hq⟩)
  exact hpG hp

theorem gen_small (P : Type u) [PartialOrder P] (k : Cardinal.{u}) (hF : FA k P) :
    SmallSat k (genTheory P {D | IsDense D}) := by
  intro T' hT' hk
  let F : Set P → Set (P × Bool) := fun D => {l | l.1 ∈ D ∧ l.2 = true}
  have hFi : Function.Injective F := by
    intro D E hDE
    ext p
    have : ((p, true) : P × Bool) ∈ F D ↔ (p, true) ∈ F E := by rw [hDE]
    simpa [F] using this
  obtain ⟨G, hG, hG'⟩ := hF {D | IsDense D ∧ F D ∈ T'} (fun D hD => hD.1) (by
    refine lt_of_le_of_lt ?_ hk
    exact Cardinal.mk_le_of_injective (f := fun D => (⟨F D.1, D.2.2⟩ : T'))
      fun s t hst => Subtype.ext (hFi (Subtype.ext_iff.1 hst)))
  obtain ⟨v, hv⟩ := (gen_iff P _).2 ⟨G, hG, hG'⟩
  refine ⟨v, fun c hc => ?_⟩
  rcases hT' hc with h | ⟨D, hD, rfl⟩
  · exact hv c (Or.inl h)
  · exact hv _ (Or.inr ⟨D, ⟨hD, hc⟩, rfl⟩)

theorem gen_width (P : Type u) [PartialOrder P] (k : Cardinal.{u}) (hk : ℵ₀ ≤ k) (hP : #P < k)
    (c : Set (P × Bool)) : #c < k := by
  refine (Cardinal.mk_set_le c).trans_lt ?_
  rw [Cardinal.mk_prod, Cardinal.lift_uzero]
  refine Cardinal.mul_lt_of_lt hk hP ?_
  exact lt_of_lt_of_le (by simp) hk

theorem OMA.solution : type_of% @OMA.S_mo_74695.main := by
  refine ⟨fun k hk => ⟨fun H => ⟨fun l hl => ?_, cc_tp hk H⟩, fun H => tp_cc hk H.1 H.2⟩,
    part2, fun P _ => ⟨gen_iff P, gen_unsat P, fun k hk hF => ⟨gen_small P k hF, fun ha hP H => ?_⟩⟩,
    fun P _ => ?_⟩
  · by_contra hcon
    obtain ⟨V, T, -, hc, hs, hns⟩ := part2 k l (not_lt.1 hcon)
    exact hns (H V T (fun c h => (hc c h).trans_lt hl) hs)
  · exact gen_unsat P ha (H P _ (fun c _ => gen_width P k hk hP c) (gen_small P k hF))
  · refine ⟨WithBot P, inferInstance, WithBot.coeOrderHom, fun D => insert ⊥ (WithBot.some '' D),
      Set.univ, ⟨⟨⊥, trivial⟩, fun _ _ _ _ => trivial, fun _ _ _ _ => ⟨⊥, trivial, bot_le, bot_le⟩⟩,
      fun D => ⟨?_, ⊥, trivial, Set.mem_insert _ _⟩⟩
    ext p
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · exact absurd h WithBot.coe_ne_bot
      · exact WithBot.coe_injective h ▸ hq
    · exact fun h => Or.inr ⟨p, h, rfl⟩
