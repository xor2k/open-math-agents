import OMAStatements.S_mo_469516

namespace OMA.P_mo_469516

open Cardinal OMA.S_mo_469516

universe u

lemma bdd {l : Cardinal.{u}} (hl : l.IsRegular) (Y : Set (L l)) (hY : #Y < l) : ∃ b, ∀ y ∈ Y, y < b := by
  have h := Ordinal.iSup_add_one_lt_of_lt_cof (a := l.ord)
    (f := fun y : Y => ((Ordinal.ToType.toOrd y.1) : Ordinal.{u})) (by rw [hl.cof_ord]; exact hY)
    (fun y : Y => (Ordinal.ToType.toOrd y.1).2)
  refine ⟨Ordinal.ToType.mk ⟨_, h⟩, fun y hy => ?_⟩
  have h2 := Ordinal.lt_iSup_add_one
    (fun y : Y => ((Ordinal.ToType.toOrd y.1) : Ordinal.{u})) ⟨y, hy⟩
  have h3 : Ordinal.ToType.toOrd y < ⟨_, h⟩ := h2
  exact Ordinal.ToType.mk.symm_apply_lt.1 h3

section
variable {l : Cardinal.{u}} (hl : l.IsRegular)
include hl

lemma no_top (a : L l) : ∃ b, a < b := by
  obtain ⟨b, hb⟩ := bdd hl {a} (by simpa using one_lt_aleph0.trans_le hl.aleph0_le)
  exact ⟨b, hb a rfl⟩

/-- A least strict upper bound. -/
lemma exists_sup (Y : Set (L l)) (hY : #Y < l) : ∃ d, (∀ y ∈ Y, y < d) ∧ ∀ c < d, ∃ y ∈ Y, c ≤ y := by
  obtain ⟨d, hd, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := L l)) {b | ∀ y ∈ Y, y < b} (bdd hl Y hY)
  refine ⟨d, hd, fun c hc => ?_⟩
  by_contra h
  push Not at h
  exact hmin c h hc

lemma closure_club (hu : ℵ₀ < l) (g : L l → L l) :
    Club Set.univ {d : L l | (∃ a, a < d) ∧ ∀ a < d, g a < d} := by
  refine ⟨Set.subset_univ _, fun a _ => ?_, fun d _ hd => ⟨hd.1, fun b hb => ?_⟩⟩
  · have hst : ∀ x : L l, ∃ y, x < y ∧ ∀ b < x, g b < y := by
      intro x
      obtain ⟨y, hy⟩ := bdd hl (insert x (g '' Set.Iio x)) (by
        refine lt_of_le_of_lt mk_insert_le (add_lt_of_lt hl.aleph0_le ?_
          (one_lt_aleph0.trans_le hl.aleph0_le))
        exact lt_of_le_of_lt mk_image_le (mk_Iio_toType_ord_lt x))
      exact ⟨y, hy x (Set.mem_insert _ _), fun b hb => hy _ (Or.inr ⟨b, hb, rfl⟩)⟩
    choose st h1 h2 using hst
    let x : ℕ → L l := fun n => Nat.rec (st a) (fun _ y => st y) n
    obtain ⟨d, hd, hd2⟩ := exists_sup hl (Set.range x)
      ((Set.countable_range x).le_aleph0.trans_lt hu)
    have hx : ∀ n, x n < d := fun n => hd _ ⟨n, rfl⟩
    have had : a < d := (h1 a).trans (hx 0)
    refine ⟨d, ⟨⟨a, had⟩, fun b hb => ?_⟩, had⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hd2 b hb
    exact (h2 (x (n + 1)) b (lt_of_le_of_lt hn (h1 (x n)))).trans (hx (n + 2))
  · obtain ⟨e, ⟨_, he⟩, h1, h2⟩ := hd.2 b hb
    exact (he b h1).trans h2

end

section
variable {k l : Cardinal.{u}} (hl : l.IsRegular) (hk : ℵ₀ < k) (hkl : k < l)
  {U : Ultrafilter (Set (L l))} (hU : NormalFine k U)
include hl hk hkl hU

lemma ae_nat {p : ℕ → Set (L l) → Prop} (h : ∀ n, ∀ᶠ t in (U : Filter (Set (L l))), p n t) :
    ∀ᶠ t in (U : Filter (Set (L l))), ∀ n, p n t := by
  have := hU.complete (ULift.{u} ℕ) (fun n t => p n.down t) (by simpa using hk) (fun n => h n.down)
  exact this.mono fun t ht n => ht ⟨n⟩

lemma ae_nomax : ∀ᶠ t in (U : Filter (Set (L l))), ∀ a ∈ t, ∃ b ∈ t, a < b := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have : ∀ t : Set (L l), ∃ a, (¬ ∀ a ∈ t, ∃ b ∈ t, a < b) → a ∈ t ∧ ∀ b ∈ t, b ≤ a := by
    intro t
    by_cases h : ∀ a ∈ t, ∃ b ∈ t, a < b
    · obtain ⟨a, _⟩ := bdd hl (∅ : Set (L l)) (by simpa using hl.pos)
      exact ⟨a, fun h' => absurd h h'⟩
    · push Not at h
      obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, fun _ => ⟨h1, h2⟩⟩
  choose f hf using this
  obtain ⟨a, ha⟩ := hU.normal f (hcon.mono fun t ht => (hf t ht).1)
  obtain ⟨b, hb⟩ := no_top hl a
  obtain ⟨t, h1, h2, h3⟩ := (hcon.and (ha.and (hU.fine b))).exists
  have := (hf t h1).2 b h3
  rw [h2] at this
  exact absurd hb (not_lt.2 this)

/-- Almost every t has a supremum d; its members are cofinal in d. -/
lemma exists_delta : ∃ δ : Set (L l) → L l, ∀ᶠ t in (U : Filter (Set (L l))),
    (∀ a ∈ t, a < δ t) ∧ ∀ c < δ t, ∃ a ∈ t, c < a := by
  have : ∀ t : Set (L l), ∃ d, #t < k → (∀ a ∈ t, a < d) ∧ ∀ c < d, ∃ a ∈ t, c ≤ a := by
    intro t
    by_cases h : #t < k
    · obtain ⟨d, hd⟩ := exists_sup hl t (h.trans hkl)
      exact ⟨d, fun _ => hd⟩
    · obtain ⟨a, _⟩ := bdd hl (∅ : Set (L l)) (by simpa using hl.pos)
      exact ⟨a, fun h' => absurd h' h⟩
  choose δ hδ using this
  refine ⟨δ, ?_⟩
  filter_upwards [hU.small, ae_nomax hl hk hkl hU] with t ht1 ht2
  have ht := And.intro ht1 ht2
  refine ⟨(hδ t ht.1).1, fun c hc => ?_⟩
  obtain ⟨a, ha, h1⟩ := (hδ t ht.1).2 c hc
  obtain ⟨b, hb, h2⟩ := ht.2 a ha
  exact ⟨b, hb, lt_of_le_of_lt h1 h2⟩

/-- Almost every t contains its limit points of cofinality omega. -/
lemma ae_closed : ∀ᶠ t in (U : Filter (Set (L l))), ∀ x, CofOmega x → Lim t x → x ∈ t := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  obtain ⟨z, _⟩ := bdd hl (∅ : Set (L l)) (by simpa using hl.pos)
  have : ∀ t : Set (L l), ∃ (x : L l) (b : ℕ → L l), (¬ ∀ x, CofOmega x → Lim t x → x ∈ t) →
      x ∉ t ∧ (∀ n, b n ∈ t ∧ b n < x) ∧ ∀ a < x, ∃ n, a < b n := by
    intro t
    by_cases h : ∀ x, CofOmega x → Lim t x → x ∈ t
    · exact ⟨z, fun _ => z, fun h' => absurd h h'⟩
    · push Not at h
      obtain ⟨x, ⟨e, he1, he2⟩, h2, h3⟩ := h
      choose b hb1 hb2 using fun n => h2.2 (e n) (he1 n)
      refine ⟨x, b, fun _ => ⟨h3, fun n => ⟨hb1 n, (hb2 n).2⟩, fun a ha => ?_⟩⟩
      obtain ⟨n, hn⟩ := he2 a ha
      exact ⟨n, lt_of_le_of_lt hn (hb2 n).1⟩
  choose x b hxb using this
  have hc : ∀ n, ∃ c, ∀ᶠ t in (U : Filter (Set (L l))), b t n = c := fun n =>
    hU.normal (fun t => b t n) (hcon.mono fun t ht => ((hxb t ht).2.1 n).1)
  choose c hc using hc
  have hG := hcon.and (ae_nat hl hk hkl hU hc)
  obtain ⟨t0, h0, h0c⟩ := hG.exists
  obtain ⟨t, ⟨h1, h1c⟩, h2⟩ := (hG.and (hU.fine (x t0))).exists
  have key : ∀ s s', (¬ ∀ x, CofOmega x → Lim s x → x ∈ s) → (¬ ∀ x, CofOmega x → Lim s' x → x ∈ s') →
      (∀ n, b s n = c n) → (∀ n, b s' n = c n) → x s ≤ x s' := by
    intro s s' hs hs' h h'
    by_contra hlt
    obtain ⟨n, hn⟩ := (hxb s hs).2.2 (x s') (not_le.1 hlt)
    have := ((hxb s' hs').2.1 n).2
    rw [h' n, ← h n] at this
    exact lt_asymm hn this
  have heq : x t = x t0 := le_antisymm (key t t0 h1 h0 h1c h0c) (key t0 t h0 h1 h0c h1c)
  rw [← heq] at h2
  exact (hxb t h1).1 h2

/-- A stationary set of points of cofinality omega reflects to sup t for almost every t. -/
lemma ae_reflect {δ : Set (L l) → L l} (hδ : ∀ᶠ t in (U : Filter (Set (L l))),
      (∀ a ∈ t, a < δ t) ∧ ∀ c < δ t, ∃ a ∈ t, c < a) {S : Set (L l)} (hS : ∀ x ∈ S, CofOmega x)
    (hst : Stat Set.univ Set.univ S) :
    ∀ᶠ t in (U : Filter (Set (L l))), Stat Set.univ (Set.Iio (δ t)) S := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have : ∀ t : Set (L l), ∃ C, ¬ Stat Set.univ (Set.Iio (δ t)) S → Club (Set.Iio (δ t)) C ∧
      ∀ x ∈ S, x ∉ C := by
    intro t
    by_cases h : Stat Set.univ (Set.Iio (δ t)) S
    · exact ⟨∅, fun h' => absurd h h'⟩
    · simp only [Stat, not_forall] at h
      obtain ⟨C, _, h1, h2⟩ := h
      exact ⟨C, fun _ => ⟨h1, fun x hx hxC => h2 ⟨x, hx, hxC⟩⟩⟩
  choose C hC using this
  have hg : ∀ a, ∃ b, ∀ᶠ t in (U : Filter (Set (L l))), ∃ x ∈ C t, a < x ∧ x < b := by
    intro a
    have : ∀ t : Set (L l), ∃ b, (¬ Stat Set.univ (Set.Iio (δ t)) S ∧ (∀ a ∈ t, a < δ t) ∧
        (∀ c < δ t, ∃ a ∈ t, c < a) ∧ a ∈ t) → b ∈ t ∧ ∃ x ∈ C t, a < x ∧ x < b := by
      intro t
      by_cases h : ¬ Stat Set.univ (Set.Iio (δ t)) S ∧ (∀ a ∈ t, a < δ t) ∧
        (∀ c < δ t, ∃ a ∈ t, c < a) ∧ a ∈ t
      · obtain ⟨h1, h2, h3, h4⟩ := h
        obtain ⟨x, hx, hax⟩ := (hC t h1).1.2.1 a (h2 a h4)
        obtain ⟨b, hb, hxb⟩ := h3 x ((hC t h1).1.1 hx)
        exact ⟨b, fun _ => ⟨hb, x, hx, hax, hxb⟩⟩
      · exact ⟨a, fun h' => absurd h' h⟩
    choose f hf using this
    have hall := hcon.and (hδ.and (hU.fine a))
    obtain ⟨b, hb⟩ := hU.normal f (hall.mono fun t ht => (hf t ⟨ht.1, ht.2.1.1, ht.2.1.2, ht.2.2⟩).1)
    refine ⟨b, (hall.and hb).mono fun t ht => ?_⟩
    have := (hf t ⟨ht.1.1, ht.1.2.1.1, ht.1.2.1.2, ht.1.2.2⟩).2
    rwa [ht.2] at this
  choose g hg using hg
  obtain ⟨d, hdS, hd0, hdg⟩ := hst _ (Set.mem_univ _) (closure_club hl (hk.trans hkl) g)
  obtain ⟨e, he1, he2⟩ := hS d hdS
  have h1 := ae_nat hl hk hkl hU fun n => hg (e n)
  obtain ⟨t, h2, h3, h4, h5⟩ := (h1.and (hcon.and (hδ.and (hU.fine d)))).exists
  refine (hC t h3).2 d hdS ((hC t h3).1.2.2 d (h4.1 d h5) ⟨hd0, fun a ha => ?_⟩)
  obtain ⟨n, hn⟩ := he2 a ha
  obtain ⟨x, hx, h6, h7⟩ := h2 n
  exact ⟨x, hx, lt_of_le_of_lt hn h6, h7.trans (hdg _ (he1 n))⟩

lemma solovay_mem {Nn : Set (Set (L l))} (hN : ∀ᶠ t in (U : Filter (Set (L l))), t ∈ Nn)
    (hcl : ∀ t ∈ Nn, closureIn t ∈ Nn) {S : L l → Set (L l)} (hS : ∀ a, ∀ x ∈ S a, CofOmega x)
    (hdis : ∀ a b x, x ∈ S a → x ∈ S b → a = b) (hst : ∀ a, Stat Set.univ Set.univ (S a)) :
    ∀ᶠ t in (U : Filter (Set (L l))), t ∈ Solovay k Nn S := by
  obtain ⟨δ, hδ⟩ := exists_delta hl hk hkl hU
  have hmono : ∀ B T, Stat (A := L l) Set.univ B T → Stat Nn B T := fun B T h C _ hC =>
    h C (Set.mem_univ _) hC
  have h1 : ∀ᶠ t in (U : Filter (Set (L l))), ∀ a ∈ t, Stat Nn (Set.Iio (δ t)) (S a) := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    obtain ⟨z, _⟩ := bdd hl (∅ : Set (L l)) (by simpa using hl.pos)
    have : ∀ t : Set (L l), ∃ a, (¬ ∀ a ∈ t, Stat Nn (Set.Iio (δ t)) (S a)) →
        a ∈ t ∧ ¬ Stat Nn (Set.Iio (δ t)) (S a) := by
      intro t
      by_cases h : ∀ a ∈ t, Stat Nn (Set.Iio (δ t)) (S a)
      · exact ⟨z, fun h' => absurd h h'⟩
      · push Not at h
        obtain ⟨a, h1, h2⟩ := h
        exact ⟨a, fun _ => ⟨h1, h2⟩⟩
    choose f hf using this
    obtain ⟨a, ha⟩ := hU.normal f (hcon.mono fun t ht => (hf t ht).1)
    obtain ⟨t, h1, h2, h3⟩ := (hcon.and (ha.and (ae_reflect hl hk hkl hU hδ (hS a) (hst a)))).exists
    have := (hf t h1).2
    rw [h2] at this
    exact this (hmono _ _ h3)
  have h2 : ∀ᶠ t in (U : Filter (Set (L l))), ∀ a, Stat Nn (Set.Iio (δ t)) (S a) → a ∈ t := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    obtain ⟨z, _⟩ := bdd hl (∅ : Set (L l)) (by simpa using hl.pos)
    have hall := (hcon.and hN).and (hδ.and ((ae_nomax hl hk hkl hU).and (ae_closed hl hk hkl hU)))
    have : ∀ t : Set (L l), ∃ a x, (((¬ ∀ a, Stat Nn (Set.Iio (δ t)) (S a) → a ∈ t) ∧ t ∈ Nn) ∧
        ((∀ a ∈ t, a < δ t) ∧ ∀ c < δ t, ∃ a ∈ t, c < a) ∧ (∀ a ∈ t, ∃ b ∈ t, a < b) ∧
          ∀ x, CofOmega x → Lim t x → x ∈ t) → a ∉ t ∧ x ∈ S a ∧ x ∈ t := by
      intro t
      by_cases h : ((¬ ∀ a, Stat Nn (Set.Iio (δ t)) (S a) → a ∈ t) ∧ t ∈ Nn) ∧
        ((∀ a ∈ t, a < δ t) ∧ ∀ c < δ t, ∃ a ∈ t, c < a) ∧ (∀ a ∈ t, ∃ b ∈ t, a < b) ∧
          ∀ x, CofOmega x → Lim t x → x ∈ t
      · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
        push Not at h1
        obtain ⟨a, h7, h8⟩ := h1
        have hclub : Club (Set.Iio (δ t)) (closureIn t) := by
          refine ⟨?_, ?_, ?_⟩
          · rintro x ⟨⟨b, hb, hxb⟩, _⟩
            exact lt_of_le_of_lt hxb (h3 b hb)
          · intro c hc
            obtain ⟨b, hb, hcb⟩ := h4 c hc
            exact ⟨b, ⟨⟨b, hb, le_rfl⟩, Or.inl hb⟩, hcb⟩
          · intro d hd hlim
            obtain ⟨b, hb, hdb⟩ := h4 d hd
            refine ⟨⟨b, hb, hdb.le⟩, Or.inr ⟨hlim.1, fun c hc => ?_⟩⟩
            obtain ⟨y, hy, hcy, hyd⟩ := hlim.2 c hc
            rcases hy.2 with hy | hy
            · exact ⟨y, hy, hcy, hyd⟩
            · obtain ⟨w, hw, h9, h10⟩ := hy.2 c hcy
              exact ⟨w, hw, h9, h10.trans hyd⟩
        obtain ⟨x, hxS, hx⟩ := h7 _ (hcl t h2) hclub
        refine ⟨a, x, fun _ => ⟨h8, hxS, ?_⟩⟩
        rcases hx.2 with hx | hx
        · exact hx
        · exact h6 x (hS a x hxS) hx
      · exact ⟨z, z, fun h' => absurd h' h⟩
    choose f x hf using this
    obtain ⟨y, hy⟩ := hU.normal x (hall.mono fun t ht => (hf t ht).2.2)
    obtain ⟨t0, h0, h0y⟩ := (hall.and hy).exists
    obtain ⟨t, ⟨h1, h1y⟩, h2⟩ := ((hall.and hy).and (hU.fine (f t0))).exists
    have e1 := (hf t0 h0).2.1
    have e2 := (hf t h1).2.1
    rw [h0y] at e1
    rw [h1y] at e2
    rw [hdis _ _ _ e1 e2] at h2
    exact (hf t h1).1 h2
  refine (((hN.and hU.small).and (ae_nomax hl hk hkl hU)).and (hδ.and (h1.and h2))).mono ?_
  rintro t ⟨⟨⟨h3, h4⟩, h5⟩, ⟨h6, h7⟩, h8, h9⟩
  refine ⟨h3, h4, h5, δ t, ⟨fun a ha => (h6 a ha).le, fun c hc => ?_⟩, Set.ext fun a => ⟨h8 a, h9 a⟩⟩
  by_contra hlt
  obtain ⟨a, ha, h10⟩ := h7 c (not_le.1 hlt)
  exact absurd h10 (not_lt.2 (hc ha))

lemma cover (t : Set (L l)) (ht : #t < k) : ∀ᶠ x in (U : Filter (Set (L l))), t ⊆ x := by
  have := hU.complete t (fun a x => a.1 ∈ x) ht fun a => hU.fine a.1
  exact this.mono fun x hx a ha => hx ⟨a, ha⟩

end

lemma pos_inj {A : Type u} [LinearOrder A] [WellFoundedLT A] {x t s : Set A} (ht : t ⊆ x) (hs : s ⊆ x)
    (h : pos x t = pos x s) : t = s := by
  have mono : ∀ a b, a ∈ x → a < b → Ordinal.type (fun p q : {c // c ∈ x ∧ c < a} => p < q) <
      Ordinal.type (fun p q : {c // c ∈ x ∧ c < b} => p < q) := by
    intro a b ha hab
    rw [Ordinal.type_lt_iff]
    refine ⟨⟨⟨⟨fun p => ⟨p.1, p.2.1, p.2.2.trans hab⟩, fun p q h => by
      simpa [Subtype.ext_iff] using h⟩, Iff.rfl⟩, ⟨a, ha, hab⟩, fun p => ⟨?_, ?_⟩⟩⟩
    · rintro ⟨q, rfl⟩; exact q.2.2
    · intro hp; exact ⟨⟨p.1, p.2.1, hp⟩, rfl⟩
  have key : ∀ t s : Set A, t ⊆ x → s ⊆ x → pos x t = pos x s → t ⊆ s := by
    intro t s ht hs h a ha
    have : Ordinal.type (fun p q : {c // c ∈ x ∧ c < a} => p < q) ∈ pos x s := by
      rw [← h]; exact ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := this
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd hab (mono a b (ht ha) h1).ne'
    · exact h1 ▸ hb
    · exact absurd hab (mono b a (hs hb) h1).ne
  exact Set.Subset.antisymm (key t s ht hs h) (key s t hs ht h.symm)

theorem main : ∀ (k l : Cardinal.{u}), k.IsRegular → l.IsRegular → ℵ₀ < k → k < l →
    ∀ (U : Ultrafilter (Set (L l))) (Nn : Set (Set (L l))), NormalFine k U →
    (∀ᶠ t in (U : Filter (Set (L l))), t ∈ Nn) →
    -- 1. covering
    (∀ s : Set (L l), #s < k → ∃ t ∈ Nn, #t < k ∧ s ⊆ t) ∧
    (∀ (x : L l) (s : Set (L l)), #s < k → Lim s x → ∃ t ∈ Nn, #t < k ∧ Lim t x) ∧
    -- 2, 3. a sequence of disjoint stationary sets gives a coding of the small sets
    ∀ S : L l → Set (L l), (∀ t ∈ Nn, closureIn t ∈ Nn) → (∀ a, ∀ x ∈ S a, CofOmega x) →
      (∀ a b x, x ∈ S a → x ∈ S b → a = b) → (∀ a, Stat Set.univ Set.univ (S a)) →
      (∀ᶠ t in (U : Filter (Set (L l))), t ∈ Solovay k Nn S) ∧
      (∀ t ∈ Solovay k Nn S, ∀ s ∈ Solovay k Nn S, ∀ d, IsLUB t d → IsLUB s d → t = s) ∧
      (∀ t : Set (L l), #t < k → ∃! x, FirstCover (Solovay k Nn S) t x) ∧
      ∀ t s x : Set (L l), FirstCover (Solovay k Nn S) t x → FirstCover (Solovay k Nn S) s x →
        (∀ o ∈ pos x t, o < k.ord) ∧ (pos x t = pos x s → t = s) := by
  intro k l _ hl hk hkl U Nn hU hN
  have hcov : ∀ s : Set (L l), #s < k → ∃ t ∈ Nn, #t < k ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, h1, h2, h3⟩ := (hN.and (hU.small.and (cover hl hk hkl hU s hs))).exists
    exact ⟨t, h1, h2, h3⟩
  refine ⟨hcov, fun x s hs hx => ?_, fun S hcl hS hdis hst => ?_⟩
  · obtain ⟨t, h1, h2, h3⟩ := hcov s hs
    refine ⟨t, h1, h2, hx.1, fun a ha => ?_⟩
    obtain ⟨b, hb, h4⟩ := hx.2 a ha
    exact ⟨b, h3 hb, h4⟩
  have hX := solovay_mem hl hk hkl hU hN hcl hS hdis hst
  have hinj : ∀ t ∈ Solovay k Nn S, ∀ s ∈ Solovay k Nn S, ∀ d, IsLUB t d → IsLUB s d → t = s := by
    rintro t ⟨_, _, _, d1, h1, h2⟩ s ⟨_, _, _, d2, h3, h4⟩ d h5 h6
    rw [h2, h4, h1.unique h5, h3.unique h6]
  refine ⟨hX, hinj, fun t ht => ?_, fun t s x ht hs => ⟨?_, pos_inj ht.2.1 hs.2.1⟩⟩
  · obtain ⟨x0, h1, h2⟩ := (hX.and (cover hl hk hkl hU t ht)).exists
    obtain ⟨d0, hd0, _⟩ := h1.2.2.2
    obtain ⟨d, ⟨x, hx, htx, hd⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := L l))
      {d | ∃ x ∈ Solovay k Nn S, t ⊆ x ∧ IsLUB x d} ⟨d0, x0, h1, h2, hd0⟩
    refine ⟨x, ⟨hx, htx, fun y hy hty d' e h3 h4 => ?_⟩, fun y hy => ?_⟩
    · rw [h3.unique hd]
      exact not_lt.1 (hmin e ⟨y, hy, hty, h4⟩)
    · obtain ⟨e, he, _⟩ := hy.1.2.2.2
      have h5 : e ≤ d := hy.2.2 x hx htx e d he hd
      have h6 : d ≤ e := not_lt.1 (hmin e ⟨y, hy.1, hy.2.1, he⟩)
      obtain rfl := le_antisymm h5 h6
      exact hinj y hy.1 x hx e he hd
  · rintro o ⟨a, _, rfl⟩
    rw [lt_ord, Ordinal.card_type]
    exact lt_of_le_of_lt (mk_le_mk_of_subset (fun b hb => hb.1)) ht.1.2.1

end OMA.P_mo_469516

theorem OMA.solution : type_of% @OMA.S_mo_469516.main := by
  exact OMA.P_mo_469516.main
