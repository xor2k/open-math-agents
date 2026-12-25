import OMAStatements.S_mo_506018

namespace OMA.P_mo_506018

open Cardinal Order OMA.S_mo_506018

universe u v

lemma sup_lt {k : Cardinal.{u}} (hk : k.IsRegular) {x : Ordinal.{u}} (hx : x < k.ord)
    (g : Ordinal.{u} → Ordinal.{u}) (hg : ∀ b < x, g b < k.ord) :
    ∃ y < k.ord, ∀ b < x, g b < y := by
  refine ⟨⨆ i : x.ToType, g (Ordinal.ToType.toOrd i) + 1, ?_, ?_⟩
  · apply Ordinal.iSup_add_one_lt_of_lt_cof
    · rw [hk.cof_ord, mk_toType]; exact lt_ord.1 hx
    · intro i; exact hg _ (Ordinal.ToType.toOrd i).2
  · intro b hb
    have := Ordinal.lt_iSup_add_one (fun i : x.ToType => g (Ordinal.ToType.toOrd i))
      (Ordinal.ToType.mk ⟨b, hb⟩)
    simpa using this

lemma succ_lt_ord {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) {x : Ordinal.{u}} (hx : x < k.ord) :
    x + 1 < k.ord := by
  have := (isSuccLimit_ord hk).succ_lt hx
  simpa using this

lemma nat_sup_lt {k : Cardinal.{u}} (hk : k.IsRegular) (hu : ℵ₀ < k)
    (x : ℕ → Ordinal.{u}) (hx : ∀ n, x n < k.ord) : ⨆ n, x n < k.ord := by
  apply Ordinal.lift_iSup_lt_of_lt_cof _ hx
  rw [Ordinal.lift_id'.{0, u}, hk.cof_ord]
  simpa using hu

lemma closure_club {k : Cardinal.{u}} (hk : k.IsRegular) (hu : ℵ₀ < k)
    (g : Ordinal.{u} → Ordinal.{u}) (hg : ∀ b < k.ord, g b < k.ord) :
    Club {d | d ≠ 0 ∧ ∀ b < d, g b < d} k.ord := by
  constructor
  · intro a ha
    have hstep : ∀ x : Ordinal.{u}, ∃ y, x < k.ord → (y < k.ord ∧ x < y ∧ ∀ b < x, g b < y) := by
      intro x
      by_cases hx : x < k.ord
      · obtain ⟨y, hy, hb⟩ := sup_lt hk hx g (fun b hb => hg b (hb.trans hx))
        refine ⟨max (x + 1) y, fun _ => ⟨max_lt (succ_lt_ord hu.le hx) hy, ?_, ?_⟩⟩
        · exact lt_max_of_lt_left (lt_add_one x)
        · intro b hbx; exact lt_max_of_lt_right (hb b hbx)
      · exact ⟨0, fun h => absurd h hx⟩
    choose st hst using hstep
    let x : ℕ → Ordinal.{u} := fun n => st^[n] (a + 1)
    have hx0 : ∀ n, x n < k.ord := by
      intro n
      induction n with
      | zero => exact succ_lt_ord hu.le ha
      | succ n ih =>
        have : x (n + 1) = st (x n) := Function.iterate_succ_apply' st n _
        rw [this]; exact (hst _ ih).1
    have hxs : ∀ n, x (n + 1) = st (x n) := fun n => Function.iterate_succ_apply' st n _
    have hbd : BddAbove (Set.range x) := ⟨k.ord, by rintro _ ⟨n, rfl⟩; exact (hx0 n).le⟩
    have hle : ∀ n, x n ≤ ⨆ n, x n := fun n => le_ciSup hbd n
    have ha1 : a < ⨆ n, x n := lt_of_lt_of_le (lt_add_one a) (hle 0)
    refine ⟨⨆ n, x n, ⟨(lt_of_le_of_lt (zero_le) ha1).ne', ?_⟩, ha1, nat_sup_lt hk hu x hx0⟩
    intro b hb
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hb
    have := (hst _ (hx0 n)).2.2 b hn
    rw [← hxs] at this
    exact this.trans_le (hle _)
  · intro d hd h0 h
    refine ⟨h0, fun b hb => ?_⟩
    obtain ⟨e, ⟨_, he⟩, hbe, hed⟩ := h b hb
    exact (he b hbe).trans hed

section
variable {P : Type v} [Preorder P]

lemma chain {k : Cardinal.{u}} (hP : ClosedBelow k P) (p : P)
    (Q : Ordinal.{u} → P → Prop) (hQ : ∀ a < k.ord, ∀ q ≤ p, ∃ r ≤ q, Q a r) :
    ∃ f : Ordinal.{u} → P, (∀ a < k.ord, f a ≤ p ∧ Q a (f a)) ∧
      ∀ a < k.ord, ∀ b < a, f a ≤ f b := by
  have : Nonempty P := ⟨p⟩
  let F : ∀ a : Ordinal.{u}, (∀ b, b < a → P) → P := fun a ih =>
    Classical.epsilon (fun q => q ≤ p ∧ Q a q ∧ ∀ b (h : b < a), q ≤ ih b h)
  let f : Ordinal.{u} → P := (wellFounded_lt (α := Ordinal.{u})).fix F
  have hf : ∀ a, f a = Classical.epsilon (fun q => q ≤ p ∧ Q a q ∧ ∀ b < a, q ≤ f b) := fun a =>
    (wellFounded_lt (α := Ordinal.{u})).fix_eq F a
  have key : ∀ a < k.ord, f a ≤ p ∧ Q a (f a) ∧ ∀ b < a, f a ≤ f b := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro ha
      rw [hf a]
      apply Classical.epsilon_spec (p := fun q => q ≤ p ∧ Q a q ∧ ∀ b < a, q ≤ f b)
      obtain ⟨q, hq⟩ := hP a ha f (fun b c hbc hc => (ih c hc (hc.trans ha)).2.2 b hbc)
      by_cases h0 : ∃ b, b < a
      · obtain ⟨b, hb⟩ := h0
        obtain ⟨r, hr, hr2⟩ := hQ a ha q ((hq b hb).trans (ih b hb (hb.trans ha)).1)
        exact ⟨r, hr.trans ((hq b hb).trans (ih b hb (hb.trans ha)).1), hr2,
          fun c hc => hr.trans (hq c hc)⟩
      · obtain ⟨r, hr, hr2⟩ := hQ a ha p le_rfl
        exact ⟨r, hr, hr2, fun c hc => absurd ⟨c, hc⟩ h0⟩
  exact ⟨f, fun a ha => ⟨(key a ha).1, (key a ha).2.1⟩, fun a ha => (key a ha).2.2⟩

lemma dist {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) (hP : ClosedBelow k P) (p : P) {c : Ordinal.{u}}
    (hc : c < k.ord) (D : Ordinal.{u} → P → Prop) (ho : ∀ a q r, r ≤ q → D a q → D a r)
    (hD : ∀ a < c, ∀ q ≤ p, ∃ r ≤ q, D a r) : ∃ q ≤ p, ∀ a < c, D a q := by
  obtain ⟨f, hf, hd⟩ := chain hP p (fun a q => a < c → D a q) (by
    intro a _ q hq
    by_cases h : a < c
    · obtain ⟨r, hr, h2⟩ := hD a h q hq
      exact ⟨r, hr, fun _ => h2⟩
    · exact ⟨q, le_rfl, fun h' => absurd h' h⟩)
  refine ⟨f c, (hf c hc).1, fun a ha => ho a _ _ (hd c hc a ha) ((hf a (ha.trans hc)).2 ha)⟩

lemma stat_up {k : Cardinal.{u}} (hk : k.IsRegular) (hu : ℵ₀ < k) (hP : ClosedBelow k P)
    {S : Set Ordinal.{u}} (hS : Stat S k.ord) (p : P) : ForcesStat p S k.ord := by
  intro q _ C hC
  obtain ⟨f, hf, hd⟩ := chain hP q (fun a r => ∃ b, C.rel r b ∧ a < b ∧ b < k.ord) hC.1
  have : ∀ a, ∃ b, a < k.ord → C.rel (f a) b ∧ a < b ∧ b < k.ord := by
    intro a
    by_cases ha : a < k.ord
    · obtain ⟨b, hb⟩ := (hf a ha).2
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose c hc using this
  obtain ⟨d, hdS, hdk, hd0, hdc⟩ := hS _ (closure_club hk hu c (fun b hb => (hc b hb).2.2))
  obtain ⟨s, hs, hs2⟩ := hC.2 d hdk hd0 (f d) (hf d hdk).1 (by
    intro a ha r hr
    have := hc a (ha.trans hdk)
    exact ⟨r, le_rfl, c a, C.mono _ _ _ (hr.trans (hd d hdk a ha)) this.1, this.2.1, hdc a ha⟩)
    (f d) le_rfl
  exact ⟨s, hs.trans (hf d hdk).1, d, hdS, hdk, hs2⟩

/-- The canonical name of a ground model set. -/
def chk (P : Type v) [Preorder P] (C : Set Ordinal.{u}) : SetName.{u} P :=
  ⟨fun _ a => a ∈ C, fun _ _ _ _ h => h⟩

def chk2 (P : Type v) [Preorder P] (R : Ordinal.{u} → Ordinal.{u} → Prop) : RelName.{u} P :=
  ⟨fun _ a b => R a b, fun _ _ _ _ _ h => h⟩

lemma club_chk {C : Set Ordinal.{u}} {o : Ordinal.{u}} (h : Club C o) (p : P) :
    ForcesClub p (chk P C) o := by
  constructor
  · intro a ha q _
    obtain ⟨b, hb, h1, h2⟩ := h.1 a ha
    exact ⟨q, le_rfl, b, hb, h1, h2⟩
  · intro d hd h0 q _ hq r _
    refine ⟨r, le_rfl, h.2 d hd h0 fun a ha => ?_⟩
    obtain ⟨_, _, b, hb, h1, h2⟩ := hq a ha q le_rfl
    exact ⟨b, hb, h1, h2⟩

lemma stat_down {o : Ordinal.{u}} {S : Set Ordinal.{u}} (p : P) (h : ForcesStat p S o) : Stat S o := by
  intro C hC
  obtain ⟨_, _, d, h1, h2, h3⟩ := h p le_rfl _ (club_chk hC p)
  exact ⟨d, h1, h2, h3⟩

lemma reg_up {k m : Cardinal.{u}} (hk : ℵ₀ ≤ k) (hP : ClosedBelow k P) (hm : m.IsRegular)
    (hmk : m ≤ k) (p : P) : ForcesReg p m.ord := by
  refine ⟨by simpa using hm.aleph0_le, fun c hc q _ F hF => ?_⟩
  obtain ⟨r, hr, hr2⟩ := dist hk hP q (hc.trans_le (ord_le_ord.2 hmk))
    (fun i r => ∃ y < m.ord, F.rel r i y)
    (fun i _ _ h ⟨y, h1, h2⟩ => ⟨y, h1, F.mono _ _ _ _ h h2⟩) hF.2
  have : ∀ i, ∃ y, i < c → y < m.ord ∧ F.rel r i y := by
    intro i
    by_cases hi : i < c
    · obtain ⟨y, hy⟩ := hr2 i hi
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose g hg using this
  obtain ⟨b, hb, hb2⟩ := sup_lt hm hc g (fun i hi => (hg i hi).1)
  refine ⟨r, hr, b, hb, fun i hi s hs y hy => ?_⟩
  rw [hF.1 s (hs.trans hr) i y (g i) hy (F.mono _ _ _ _ hs (hg i hi).2)]
  exact hb2 i hi

lemma reg_down {d : Ordinal.{u}} (p : P) (h : ForcesReg p d) :
    ∃ m : Cardinal.{u}, m.IsRegular ∧ m.ord = d := by
  have key : d.cof.ord = d := by
    by_contra hne
    have hlt : d.cof.ord < d := lt_of_le_of_ne (Ordinal.ord_cof_le d) hne
    obtain ⟨ι, f, hf, hι⟩ := Ordinal.exists_lsub_cof d
    have : #d.cof.ord.ToType = #ι := by rw [hι]; simp
    obtain ⟨e⟩ := Cardinal.eq.1 this
    let g : Ordinal.{u} → Ordinal.{u} := fun i =>
      if hi : i < d.cof.ord then f (e (Ordinal.ToType.mk ⟨i, hi⟩)) else 0
    have hfd : ∀ i, f i < d := fun i => by
      have := Ordinal.lt_lsub f i
      rwa [hf] at this
    obtain ⟨r, _, b, hb, hb2⟩ := h.2 _ hlt p le_rfl (chk2 P fun i y => y = g i)
      ⟨fun _ _ _ _ _ h1 h2 => h1.trans h2.symm, fun i hi q _ => ⟨q, le_rfl, g i, by
        simp only [g, dif_pos hi]; exact hfd _, rfl⟩⟩
    have : Ordinal.lsub f ≤ b := by
      rw [Ordinal.lsub_le_iff]
      intro i
      have hi : ((Ordinal.ToType.toOrd (e.symm i)) : Ordinal) < d.cof.ord :=
        (Ordinal.ToType.toOrd (e.symm i)).2
      have := hb2 _ hi r le_rfl _ rfl
      have h3 : g (Ordinal.ToType.toOrd (e.symm i)) = f i := by
        simp only [g]
        rw [dif_pos hi]
        congr 1
        have : (⟨((Ordinal.ToType.toOrd (e.symm i)) : Ordinal), hi⟩ : Set.Iio d.cof.ord) =
          Ordinal.ToType.toOrd (e.symm i) := rfl
        rw [this]
        simp
      rwa [h3] at this
    rw [hf] at this
    exact absurd hb (not_lt.2 this)
  refine ⟨d.cof, ⟨?_, ?_⟩, key⟩
  · have := h.1
    rw [← key] at this
    simpa using this
  · rw [key]

lemma sl_up {k : Cardinal.{u}} (hk : k.IsInaccessible) (hP : ClosedBelow k P) (p : P) :
    ForcesStrongLimit p k.ord := by
  intro c hc X q _
  have hk0 := hk.aleph0_lt.le
  set n : Cardinal.{u} := succ (2 ^ c.card) with hn
  have hnk : n < k := hk.isSuccLimit.succ_lt (hk.isStrongPrelimit (lt_ord.1 hc))
  let dec : P → Ordinal.{u} → Ordinal.{u} → Prop := fun r i a => X.rel r i a ∨ ∀ s ≤ r, ¬ X.rel s i a
  have hop : ∀ i a q r, r ≤ q → dec q i a → dec r i a := by
    rintro i a q r hr (h | h)
    · exact Or.inl (X.mono _ _ _ _ hr h)
    · exact Or.inr fun s hs => h s (hs.trans hr)
  obtain ⟨r, hr, hr2⟩ := dist hk0 hP q (ord_lt_ord.2 hnk) (fun i r => ∀ a < c, dec r i a)
    (fun i q r h1 h2 a ha => hop i a q r h1 (h2 a ha)) (by
      intro i _ q' _
      exact dist hk0 hP q' hc (fun a r => dec r i a) (fun a q r => hop i a q r) (by
        intro a _ q'' _
        by_cases h : ∃ s ≤ q'', X.rel s i a
        · obtain ⟨s, hs, h⟩ := h
          exact ⟨s, hs, Or.inl h⟩
        · exact ⟨q'', le_rfl, Or.inr fun s hs h' => h ⟨s, hs, h'⟩⟩))
  let A : n.ord.ToType → Set c.ToType := fun i =>
    {a | X.rel r (Ordinal.ToType.toOrd i) (Ordinal.ToType.toOrd a)}
  have hA : ¬ Function.Injective A := by
    intro hinj
    have := mk_le_of_injective hinj
    rw [mk_ord_toType, mk_set, mk_toType] at this
    exact absurd (lt_succ (2 ^ c.card : Cardinal.{u})) (not_lt.2 this)
  have hA2 : ∃ i j : n.ord.ToType, i < j ∧ A i = A j := by
    simp only [Function.Injective, not_forall] at hA
    obtain ⟨i, j, h1, h2⟩ := hA
    rcases lt_or_gt_of_ne h2 with h | h
    · exact ⟨i, j, h, h1⟩
    · exact ⟨j, i, h, h1.symm⟩
  obtain ⟨i, j, hij, hAij⟩ := hA2
  have hiff : ∀ a < c, X.rel r (Ordinal.ToType.toOrd i) a ↔ X.rel r (Ordinal.ToType.toOrd j) a := by
    intro a ha
    have := Set.ext_iff.1 hAij (Ordinal.ToType.mk ⟨a, ha⟩)
    simpa [A] using this
  have hin : ((Ordinal.ToType.toOrd i) : Ordinal) < n.ord := (Ordinal.ToType.toOrd i).2
  have hjn : ((Ordinal.ToType.toOrd j) : Ordinal) < n.ord := (Ordinal.ToType.toOrd j).2
  refine ⟨r, hr, Ordinal.ToType.toOrd i, Ordinal.ToType.toOrd j, ?_, hjn.trans (ord_lt_ord.2 hnk), fun a ha s hs => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Ordinal.ToType.mk.symm.lt_iff_lt.2 hij
  · rcases hr2 _ hin a ha with h' | h'
    · exact ⟨s, le_rfl, X.mono _ _ _ _ hs ((hiff a ha).1 h')⟩
    · exact absurd h (h' s hs)
  · rcases hr2 _ hjn a ha with h' | h'
    · exact ⟨s, le_rfl, X.mono _ _ _ _ hs ((hiff a ha).2 h')⟩
    · exact absurd h (h' s hs)

lemma sl_down {k : Cardinal.{u}} (p : P) (h : ForcesStrongLimit p k.ord) (x : Cardinal.{u})
    (hx : x < k) : 2 ^ x < k := by
  by_contra hcon
  have hle : #k.ord.ToType ≤ #(Set x.ord.ToType) := by
    rw [mk_ord_toType, mk_set, mk_ord_toType]; exact not_lt.1 hcon
  obtain ⟨e⟩ := hle
  obtain ⟨r, _, i, j, hij, hj, hr⟩ := h x.ord (ord_lt_ord.2 hx) (chk2 P fun i a =>
    ∃ (hi : i < k.ord) (ha : a < x.ord), Ordinal.ToType.mk ⟨a, ha⟩ ∈ e (Ordinal.ToType.mk ⟨i, hi⟩))
    p le_rfl
  have hi := hij.trans hj
  have : e (Ordinal.ToType.mk ⟨i, hi⟩) = e (Ordinal.ToType.mk ⟨j, hj⟩) := by
    ext a
    obtain ⟨⟨a, ha⟩, rfl⟩ := Ordinal.ToType.mk.surjective a
    constructor
    · intro h1
      obtain ⟨_, _, _, _, h2⟩ := (hr a ha r le_rfl).1 ⟨hi, ha, h1⟩
      exact h2
    · intro h1
      obtain ⟨_, _, _, _, h2⟩ := (hr a ha r le_rfl).2 ⟨hj, ha, h1⟩
      exact h2
  have := Ordinal.ToType.mk.injective (e.injective this)
  exact hij.ne (congrArg Subtype.val this)

lemma mahlo_iff {k : Cardinal.{u}} (hk : k.IsRegular) (hu : ℵ₀ < k) (hP : ClosedBelow k P)
    [Nonempty P] : Mahlo k ↔ ∀ p : P, ForcesMahlo p k.ord := by
  constructor
  · rintro ⟨h1, h2⟩ p
    refine ⟨omega0_lt_ord.2 hu, reg_up hu.le hP hk le_rfl p, sl_up h1 hP p, fun q _ C hC => ?_⟩
    obtain ⟨r, hr, d, ⟨m, hm, rfl⟩, h3, h4⟩ := stat_up hk hu hP h2 q q le_rfl C hC
    exact ⟨r, hr, m.ord, h3, h4, reg_up hu.le hP hm (ord_lt_ord.1 h3).le r⟩
  · intro h
    obtain ⟨p⟩ := ‹Nonempty P›
    obtain ⟨_, _, h3, h4⟩ := h p
    refine ⟨⟨hu, hk.le_cof_ord, fun x hx => sl_down p h3 x hx⟩, fun C hC => ?_⟩
    obtain ⟨r, _, d, h5, h6, h7⟩ := h4 p le_rfl _ (club_chk hC p)
    exact ⟨d, reg_down r h7, h5, h6⟩

end

lemma coll_closed {k : Cardinal.{u}} (hk : k.IsRegular) (l : Cardinal.{u}) : ClosedBelow k (Coll k l) := by
  intro d hd f hf
  classical
  have hcomp : ∀ a < d, ∀ b < d, ∀ i y z, (f a).fn i = some y → (f b).fn i = some z → y = z := by
    intro a ha b hb i y z h1 h2
    rcases lt_trichotomy a b with h | h | h
    · have := hf a b h hb i y h1
      rw [h2] at this; exact (Option.some.inj this).symm
    · subst h; rw [h1] at h2; exact Option.some.inj h2
    · have := hf b a h ha i z h2
      rw [h1] at this; exact Option.some.inj this
  let g : k.ord.ToType → Option l.ord.ToType := fun i =>
    if h : ∃ y, ∃ a < d, (f a).fn i = some y then some h.choose else none
  have hg : ∀ a < d, ∀ i y, (f a).fn i = some y → g i = some y := by
    intro a ha i y h
    have hex : ∃ y, ∃ a < d, (f a).fn i = some y := ⟨y, a, ha, h⟩
    simp only [g, dif_pos hex]
    obtain ⟨b, hb, h2⟩ := hex.choose_spec
    rw [hcomp b hb a ha i _ _ h2 h]
  have hsub : {i | g i ≠ none} ⊆ ⋃ a : d.ToType, {i | (f (Ordinal.ToType.toOrd a)).fn i ≠ none} := by
    intro i hi
    by_cases h : ∃ y, ∃ a < d, (f a).fn i = some y
    · obtain ⟨y, a, ha, h⟩ := h
      refine Set.mem_iUnion.2 ⟨Ordinal.ToType.mk ⟨a, ha⟩, ?_⟩
      simp [h]
    · exact absurd (dif_neg h) hi
  refine ⟨⟨g, ?_⟩, fun a ha i y h => hg a ha i y h⟩
  refine lt_of_le_of_lt (mk_le_mk_of_subset hsub) ?_
  rw [card_iUnion_lt_iff_forall_of_isRegular hk (by rw [mk_toType]; exact lt_ord.1 hd)]
  intro a
  exact (f _).small

lemma coll_extend {k l : Cardinal.{u}} (hk : ℵ₀ ≤ k) (p : Coll k l) (i : k.ord.ToType)
    (hi : p.fn i = none) (y : l.ord.ToType) : ∃ q ≤ p, q.fn i = some y := by
  classical
  refine ⟨⟨Function.update p.fn i (some y), ?_⟩, ?_, by simp⟩
  · have hsub : {j | Function.update p.fn i (some y) j ≠ none} ⊆ insert i {j | p.fn j ≠ none} := by
      intro j hj
      by_cases h : j = i
      · exact Or.inl h
      · right; simpa [Function.update_of_ne h] using hj
    refine lt_of_le_of_lt (mk_le_mk_of_subset hsub) (lt_of_le_of_lt mk_insert_le ?_)
    exact add_lt_of_lt hk p.small (one_lt_aleph0.trans_le hk)
  · intro j z hj
    have : j ≠ i := by rintro rfl; rw [hi] at hj; cases hj
    simpa [Function.update_of_ne this] using hj

instance (k l : Cardinal.{u}) [Fact (0 < k)] : Nonempty (Coll k l) :=
  ⟨⟨fun _ => none, by simpa using Fact.out⟩⟩

theorem main : ∀ k : Cardinal.{u}, k.IsRegular → ℵ₀ < k →
    -- 1, 2: posets with lower bounds for descending sequences of length below k
    (∀ (P : Type v) [Preorder P] [Nonempty P], ClosedBelow k P →
      (∀ S : Set Ordinal.{u}, Stat S k.ord ↔ ∀ p : P, ForcesStat p S k.ord) ∧
      (Mahlo k ↔ ∀ p : P, ForcesMahlo p k.ord)) ∧
    -- 3: the collapse Coll(k, l)
    (∀ l : Cardinal.{u}, ClosedBelow k (Coll k l) ∧
      (Mahlo k ↔ ∀ p : Coll k l, ForcesMahlo p k.ord) ∧
      (k ≤ l → (∀ (i : k.ord.ToType) (p : Coll k l), ∃ q ≤ p, ∃ y, q.fn i = some y) ∧
        ∀ (y : l.ord.ToType) (p : Coll k l), ∃ q ≤ p, ∃ i, q.fn i = some y)) := by
  intro k hk hu
  refine ⟨fun P _ _ hP => ⟨fun S => ⟨fun h p => stat_up hk hu hP h p, fun h => ?_⟩, mahlo_iff hk hu hP⟩,
    fun l => ⟨coll_closed hk l, ?_, fun hl => ⟨fun i p => ?_, fun y p => ?_⟩⟩⟩
  · exact stat_down (Classical.arbitrary P) (h _)
  · have : Fact (0 < k) := ⟨hk.pos⟩
    exact mahlo_iff hk hu (coll_closed hk l)
  · rcases h : p.fn i with _ | y
    · have : Nonempty l.ord.ToType := by
        rw [← mk_ne_zero_iff, mk_ord_toType]; exact (hk.pos.trans_le hl).ne'
      obtain ⟨y⟩ := this
      obtain ⟨q, h1, h2⟩ := coll_extend hu.le p i h y
      exact ⟨q, h1, y, h2⟩
    · exact ⟨p, le_rfl, y, h⟩
  · have : ∃ i, p.fn i = none := by
      by_contra hcon
      push Not at hcon
      have h1 : #{i // p.fn i ≠ none} = k := by
        exact (Cardinal.eq.2 ⟨Equiv.subtypeUnivEquiv hcon⟩).trans (mk_ord_toType k)
      exact absurd p.small (by rw [h1]; exact lt_irrefl _)
    obtain ⟨i, hi⟩ := this
    obtain ⟨q, h1, h2⟩ := coll_extend hu.le p i hi y
    exact ⟨q, h1, i, h2⟩

end OMA.P_mo_506018

theorem OMA.solution : type_of% @OMA.S_mo_506018.main := by
  exact OMA.P_mo_506018.main
