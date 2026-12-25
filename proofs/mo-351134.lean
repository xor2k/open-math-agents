import OMAStatements.S_mo_351134

open OMA.S_mo_351134 Ordinal

universe u w v

section
variable {B : Type w} [CompleteBooleanAlgebra B]

theorem otGe_eq (x : Ordinal.{u} → B) (b a : Ordinal.{u}) :
    otGe x b a = ⨅ c : Set.Iio b, ⨆ d : Set.Iio a, x d.1 ⊓ otGe x c.1 d.1 := by
  rw [otGe]

theorem ot_step {x : Ordinal.{u} → B} {b c a : Ordinal.{u}} (hc : c < b) :
    otGe x b a ≤ ⨆ d : Set.Iio a, x d.1 ⊓ otGe x c d.1 := by
  rw [otGe_eq]
  exact iInf_le (fun c : Set.Iio b => ⨆ d : Set.Iio a, x d.1 ⊓ otGe x c.1 d.1) ⟨c, hc⟩

theorem ot_anti (x : Ordinal.{u} → B) {b b' : Ordinal.{u}} (hb : b' ≤ b) (a : Ordinal.{u}) :
    otGe x b a ≤ otGe x b' a := by
  rw [otGe_eq x b']
  exact le_iInf fun c => ot_step (lt_of_lt_of_le c.2 hb)

theorem ot_mono (x : Ordinal.{u} → B) (b : Ordinal.{u}) {a a' : Ordinal.{u}} (ha : a ≤ a') :
    otGe x b a ≤ otGe x b a' := by
  rw [otGe_eq x b a']
  exact le_iInf fun c => (ot_step c.2).trans
    (iSup_le fun d => le_iSup (fun d : Set.Iio a' => x d.1 ⊓ otGe x c.1 d.1) ⟨d.1, lt_of_lt_of_le d.2 ha⟩)

theorem ot_local {x y : Ordinal.{u} → B} (b : Ordinal.{u}) :
    ∀ a : Ordinal.{u}, (∀ d < a, x d = y d) → otGe x b a = otGe y b a := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro a h
    rw [otGe_eq x, otGe_eq y]
    refine iInf_congr fun c => iSup_congr fun d => ?_
    rw [h d.1 d.2, ih c.1 c.2 d.1 fun e he => h e (lt_trans he d.2)]

theorem ex_ne {ι : Type*} {r : B} (hr : r ≠ ⊥) {g : ι → B} (h : r ≤ ⨆ i, g i) : ∃ i, r ⊓ g i ≠ ⊥ := by
  by_contra hcon
  push Not at hcon
  apply hr
  rw [← inf_eq_left.2 h, inf_iSup_eq]
  exact iSup_eq_bot.2 hcon

theorem ot_le (x : Ordinal.{u} → B) (c : Ordinal.{u}) :
    ∀ (a : Ordinal.{u}) (r : B), r ≠ ⊥ → r ≤ otGe x c a → c ≤ a := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro a r hr h
    refine le_of_forall_lt fun c' hc' => ?_
    obtain ⟨d, hd⟩ := ex_ne hr (h.trans (ot_step hc'))
    exact (ih c' hc' d.1 _ hd (inf_le_right.trans inf_le_right)).trans_lt d.2

theorem ot_bdd (x : Ordinal.{u} → B) {c a b : Ordinal.{u}} {r : B} (hr : r ≠ ⊥) (h : r ≤ otGe x c a)
    (hb : ∀ d < a, r ⊓ x d ≠ ⊥ → d < b) : c ≤ b := by
  refine le_of_forall_lt fun c' hc' => ?_
  obtain ⟨d, hd⟩ := ex_ne hr (h.trans (ot_step hc'))
  refine (ot_le x c' d.1 _ hd (inf_le_right.trans inf_le_right)).trans_lt (hb d.1 d.2 ?_)
  exact fun h0 => hd (le_bot_iff.1 (h0 ▸ inf_le_inf_left _ inf_le_left))

theorem mono_use {S : Ordinal.{u} → B} {k : Ordinal.{u}} {f : Finset Ordinal.{u} → Bool} {m : ℕ} {i : Bool}
    {q : B} (hq : q ≠ ⊥) (h1 : q ≤ mono S k f m i) (t : Finset Ordinal.{u}) (ht : t.card = m)
    (htk : ∀ a ∈ t, a < k) (hS : ∀ a ∈ t, q ≤ S a) : f t = i := by
  by_contra hne
  apply hq
  have h2 : q ≤ (⨅ a ∈ t, S a)ᶜ := h1.trans (iInf_le (fun t : {t : Finset Ordinal.{u} //
    t.card = m ∧ (∀ a ∈ t, a < k) ∧ f t ≠ i} => (⨅ a ∈ t.1, S a)ᶜ) ⟨t, ht, htk, hne⟩)
  have h3 : q ≤ ⨅ a ∈ t, S a := le_iInf₂ hS
  exact le_bot_iff.1 ((le_inf h3 h2).trans inf_compl_eq_bot.le)

theorem hom_col {S : Ordinal.{u} → B} {k : Ordinal.{u}} {f : Finset Ordinal.{u} → Bool} (m : ℕ)
    {q : B} (hq : q ≠ ⊥) (h1 : q ≤ hom S k f) : ∃ i, q ⊓ mono S k f m i ≠ ⊥ :=
  ex_ne hq (h1.trans (iInf_le _ m))

theorem h_le (x : Ordinal.{u} → B) (a : Ordinal.{u}) : h x a ≤ x a := inf_le_left

theorem iter_le (x : Ordinal.{u} → B) (n : ℕ) (a : Ordinal.{u}) : (h^[n] x) a ≤ x a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (h_le _ a).trans ih

theorem iter_anti (x : Ordinal.{u} → B) {n n' : ℕ} (hn : n ≤ n') (a : Ordinal.{u}) :
    (h^[n'] x) a ≤ (h^[n] x) a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact iter_le _ k a

theorem iter_local {x y : Ordinal.{u} → B} {a : Ordinal.{u}} (h1 : ∀ d < a, x d = y d) (h2 : x a ≤ y a)
    (n : ℕ) : (∀ d < a, (h^[n] x) d = (h^[n] y) d) ∧ (h^[n] x) a ≤ (h^[n] y) a := by
  induction n with
  | zero => exact ⟨h1, h2⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨fun d hd => ?_, ?_⟩
    · show _ ⊓ _ = _ ⊓ _
      rw [ih.1 d hd, ot_local d d fun e he => ih.1 e (he.trans hd)]
    · show _ ⊓ _ ≤ _ ⊓ _
      rw [ot_local a a ih.1]
      exact inf_le_inf_right _ ih.2

theorem addTop_lt (S : Ordinal.{u} → B) {k d : Ordinal.{u}} (hd : d < k) : addTop S k d = S d := by
  simp [addTop, hd.ne, hd]

theorem addTop_self (S : Ordinal.{u} → B) (k : Ordinal.{u}) : addTop S k k = ⊤ := by simp [addTop]

theorem one_ot (S : Ordinal.{u} → B) (k : Ordinal.{u}) : (h^[1] (addTop S k)) k = otGe S k k := by
  show _ ⊓ _ = _
  rw [addTop_self, top_inf_eq]
  exact ot_local k k fun d hd => addTop_lt S hd

/-- No homogeneous set of the order type of a non-cardinal. -/
theorem sierp {k : Ordinal.{u}} (hk : ω ≤ k) (hkc : k.card.ord ≠ k) : ∃ f : Finset Ordinal.{u} → Bool,
    ∀ {B : Type w} [CompleteBooleanAlgebra B] (S : Ordinal.{u} → B), hom S k f ⊓ otGe S k k = ⊥ := by
  classical
  have hlt : k.card.ord < k := lt_of_le_of_ne (Cardinal.ord_le.2 le_rfl) hkc
  obtain ⟨g⟩ : Nonempty (Set.Iio k ≃ Set.Iio k.card.ord) := by
    rw [← Cardinal.eq, Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
  let e : Ordinal.{u} → Ordinal.{u} := fun a => if ha : a < k then (g ⟨a, ha⟩).1 else 0
  have he : ∀ a < k, e a < k.card.ord := fun a ha => by
    simp only [e, dif_pos ha]; exact (g ⟨a, ha⟩).2
  have hei : ∀ a < k, ∀ b < k, e a = e b → a = b := fun a ha b hb hab => by
    simp only [e, dif_pos ha, dif_pos hb] at hab
    exact Subtype.ext_iff.1 (g.injective (Subtype.ext hab))
  refine ⟨fun t => decide (∃ a ∈ t, ∃ b ∈ t, a < b ∧ e a < e b), fun {B} _ S => ?_⟩
  have hf : ∀ a b, a < b → (decide (∃ x ∈ ({a, b} : Finset Ordinal.{u}), ∃ y ∈ ({a, b} : Finset Ordinal.{u}),
      x < y ∧ e x < e y) = true ↔ e a < e b) := by
    intro a b hab
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨x, hx, y, hy, h1, h2⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (lt_irrefl _ h1).elim
      · exact h2
      · exact (lt_asymm h1 hab).elim
      · exact (lt_irrefl _ h1).elim
    · exact fun h => ⟨a, by simp, b, by simp, hab, h⟩
  by_contra hr
  obtain ⟨i, hi⟩ := hom_col 2 hr inf_le_left
  set r' := (hom S k _ ⊓ otGe S k k) ⊓ mono S k _ 2 i with hr'
  have hcol : ∀ q : B, q ≠ ⊥ → q ≤ r' → ∀ a b, a < b → b < k → q ≤ S a → q ≤ S b →
      (e a < e b ↔ i = true) := by
    intro q hq hqr a b hab hbk ha hb
    have h1 := mono_use hq (hqr.trans inf_le_right) {a, b} (Finset.card_pair hab.ne)
      (by
        intro c hc
        rw [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact hab.trans hbk
        · exact hbk)
      (by
        intro c hc
        rw [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ha
        · exact hb)
    rw [← hf a b hab, ← h1]
  have hot : r' ≤ otGe S k k := inf_le_left.trans inf_le_right
  cases i with
  | true =>
    have key : ∀ c d : Ordinal.{u}, ∀ q : B, q ≠ ⊥ → q ≤ r' → d < k → q ≤ S d → q ≤ otGe S c d →
        c ≤ e d := by
      intro c
      induction c using WellFoundedLT.induction with
      | ind c ih =>
        intro d q hq hqr hd hqd hqo
        refine le_of_forall_lt fun c' hc' => ?_
        obtain ⟨d', hd'⟩ := ex_ne hq (hqo.trans (ot_step hc'))
        have h1 := ih c' hc' d'.1 _ hd' (inf_le_left.trans hqr) (lt_trans d'.2 hd)
          (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
        exact h1.trans_lt ((hcol _ hd' (inf_le_left.trans hqr) d'.1 d d'.2 hd
          (inf_le_right.trans inf_le_left) (inf_le_left.trans hqd)).2 rfl)
    obtain ⟨d, hd⟩ := ex_ne hi (hot.trans (ot_step hlt))
    exact absurd (key _ d.1 _ hd inf_le_left d.2 (inf_le_right.trans inf_le_left)
      (inf_le_right.trans inf_le_right)) (not_le.2 (he d.1 d.2))
  | false =>
    let U : Set Ordinal.{u} := {d | d ≤ k ∧ r' ⊓ otGe S ω d ≠ ⊥}
    have hU : U.Nonempty := ⟨k, le_rfl, by
      rw [inf_eq_left.2 (hot.trans (ot_anti S hk k))]; exact hi⟩
    obtain ⟨d0, ⟨hd0k, hd0⟩, hmin⟩ := wellFounded_lt.has_min U hU
    set q0 := r' ⊓ otGe S ω d0 with hq0
    have hnext : ∀ a < d0, q0 ⊓ S a ≠ ⊥ → ∃ a', a < a' ∧ a' < d0 ∧ q0 ⊓ S a ⊓ S a' ≠ ⊥ := by
      intro a ha hne
      by_contra hcon
      push Not at hcon
      refine hmin a ⟨ha.le.trans hd0k, fun h0 => hne (le_bot_iff.1 (le_trans (le_inf ?_ ?_) h0.le))⟩ ha
      · exact inf_le_left.trans inf_le_left
      · rw [otGe_eq S ω a]
        refine le_iInf fun c => ?_
        have h1 : q0 ⊓ S a ≤ ⨆ d : Set.Iio d0, S d.1 ⊓ otGe S (Order.succ c.1) d.1 :=
          (inf_le_left.trans inf_le_right).trans (ot_step (isSuccLimit_omega0.succ_lt c.2))
        rw [← inf_eq_left.2 h1, inf_iSup_eq]
        refine iSup_le fun d => ?_
        rcases lt_or_ge a d.1 with had | hda
        · refine le_trans ?_ bot_le
          rw [← hcon d.1 had d.2]
          exact inf_le_inf_left _ inf_le_left
        · exact (inf_le_right.trans inf_le_right).trans
            ((ot_mono S _ hda).trans (ot_step (Order.lt_succ c.1)))
    let W : Set Ordinal.{u} := {c | ∃ a < d0, q0 ⊓ S a ≠ ⊥ ∧ e a = c}
    have hW : W.Nonempty := by
      obtain ⟨d, hd⟩ := ex_ne hd0 ((inf_le_right : q0 ≤ _).trans (ot_step omega0_pos))
      exact ⟨e d.1, d.1, d.2, fun h0 => hd (le_bot_iff.1 (h0 ▸ inf_le_inf_left _ inf_le_left)), rfl⟩
    obtain ⟨_, ⟨a, ha, hne, rfl⟩, hmin'⟩ := wellFounded_lt.has_min W hW
    obtain ⟨a', haa, ha', hne'⟩ := hnext a ha hne
    have h1 := hcol _ hne' ((inf_le_left.trans inf_le_left).trans inf_le_left) a a' haa
      (ha'.trans_le hd0k) (inf_le_left.trans inf_le_right) inf_le_right
    have h2 : ¬ e a < e a' := fun h => Bool.false_ne_true (h1.1 h)
    have h3 : e a' < e a := lt_of_le_of_ne (not_lt.1 h2) fun h =>
      haa.ne' (hei a' (ha'.trans_le hd0k) a (ha.trans_le hd0k) h)
    refine hmin' (e a') ⟨a', ha', fun h0 => hne' (le_bot_iff.1 (h0 ▸ ?_)), rfl⟩ h3
    exact inf_le_inf_right _ inf_le_left

/-- omega has no homogeneous sets of order type omega for one coloring of all finite sets. -/
theorem omega_col : ∃ f : Finset Ordinal.{u} → Bool,
    ∀ {B : Type w} [CompleteBooleanAlgebra B] (S : Ordinal.{u} → B), hom S ω f ⊓ otGe S ω ω = ⊥ := by
  classical
  refine ⟨fun t => decide (∀ a ∈ t, (t.card : Ordinal.{u}) ≤ a), fun {B} _ S => ?_⟩
  by_contra hr
  have ext : ∀ (j : ℕ) (b : Ordinal.{u}) (q : B), b < ω → q ≠ ⊥ → q ≤ otGe S ω ω →
      ∃ (t : Finset Ordinal.{u}) (q' : B), t.card = j ∧ (∀ a ∈ t, b < a ∧ a < ω) ∧ q' ≠ ⊥ ∧ q' ≤ q ∧
        ∀ a ∈ t, q' ≤ S a := by
    intro j
    induction j with
    | zero => exact fun b q _ hq _ => ⟨∅, q, rfl, by simp, hq, le_rfl, by simp⟩
    | succ j ih =>
      intro b q hb hq hqo
      obtain ⟨a, ha, hne, hab⟩ : ∃ a < ω, q ⊓ S a ≠ ⊥ ∧ b < a := by
        by_contra hcon
        push Not at hcon
        have h1 := ot_bdd S hq hqo fun d hd hne => Order.lt_succ_of_le (hcon d hd hne)
        exact absurd (isSuccLimit_omega0.succ_lt hb) (not_lt.2 h1)
      obtain ⟨t, q', h1, h2, h3, h4, h5⟩ := ih a _ ha hne (inf_le_left.trans hqo)
      refine ⟨insert a t, q', ?_, ?_, h3, h4.trans inf_le_left, ?_⟩
      · rw [Finset.card_insert_of_notMem fun hat => lt_irrefl _ (h2 a hat).1, h1]
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact ⟨hab, ha⟩
        · exact ⟨hab.trans (h2 c hc).1, (h2 c hc).2⟩
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact h4.trans inf_le_right
        · exact h5 c hc
  obtain ⟨⟨m, hm⟩, hd⟩ := ex_ne hr (inf_le_right.trans (ot_step omega0_pos))
  obtain ⟨m, rfl⟩ := lt_omega0.1 hm
  obtain ⟨i, hi⟩ := hom_col (m + 1) hd (inf_le_left.trans inf_le_left)
  obtain ⟨t, q, h1, h2, h3, h4, h5⟩ := ext m m _ hm hi
    (inf_le_left.trans (inf_le_left.trans inf_le_right))
  obtain ⟨t', q', h1', h2', h3', h4', h5'⟩ := ext (m + 1) (m + 1 : ℕ) _ (natCast_lt_omega0 _) hi
    (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hmt : (m : Ordinal.{u}) ∉ t := fun h => lt_irrefl _ (h2 _ h).1
  have c1 := mono_use h3 (h4.trans inf_le_right) (insert (m : Ordinal.{u}) t)
    (by rw [Finset.card_insert_of_notMem hmt, h1])
    (by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hm
      · exact (h2 a ha).2)
    (by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact h4.trans (inf_le_left.trans (inf_le_right.trans inf_le_left))
      · exact h5 a ha)
  have c2 := mono_use h3' (h4'.trans inf_le_right) t' h1' (fun a ha => (h2' a ha).2) h5'
  have d1 : ¬ ∀ a ∈ insert (m : Ordinal.{u}) t, ((insert (m : Ordinal.{u}) t).card : Ordinal.{u}) ≤ a := by
    intro h
    have h6 := h m (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hmt, h1, Nat.cast_le] at h6
    omega
  have d2 : ∀ a ∈ t', (t'.card : Ordinal.{u}) ≤ a := fun a ha => by
    rw [h1']; exact (h2' a ha).1.le
  rw [← c2, decide_eq_true d2, decide_eq_true_iff] at c1
  exact d1 c1

end

/-- The Ramsey property for homogeneous sets in V^B, B from a family of algebras. -/
def Good {J : Type v} (B : J → Type w) [∀ j, CompleteBooleanAlgebra (B j)] (n : ℕ) (k : Ordinal.{u}) :
    Prop :=
  ∀ f : Finset Ordinal.{u} → Bool, ∃ (j : J) (S : Ordinal.{u} → B j),
    hom S k f ⊓ (h^[n] (addTop S k)) k ≠ ⊥

section
variable {J : Type v} (B : J → Type w) [∀ j, CompleteBooleanAlgebra (B j)]

theorem good_mono {n n' : ℕ} (hn : n ≤ n') {k : Ordinal.{u}} (H : Good B n' k) : Good B n k := by
  intro f
  obtain ⟨j, S, h1⟩ := H f
  exact ⟨j, S, fun h0 => h1 (le_bot_iff.1 (h0 ▸ inf_le_inf_left _ (iter_anti _ hn k)))⟩

theorem good_card {k : Ordinal.{u}} (hk : ω ≤ k) (H : Good B 1 k) : InfCard k := by
  refine ⟨hk, ?_⟩
  by_contra hcon
  obtain ⟨f, hf⟩ := sierp.{u, w} hk hcon
  obtain ⟨j, S, h1⟩ := H f
  rw [one_ot] at h1
  exact h1 (hf S)

theorem good_omega (H : Good B 1 (ω : Ordinal.{u})) : False := by
  obtain ⟨f, hf⟩ := omega_col.{u, w}
  obtain ⟨j, S, h1⟩ := H f
  rw [one_ot] at h1
  exact h1 (hf S)

theorem good_step (n : ℕ) (k : Ordinal.{u}) (hn : 1 ≤ n) (hk : InfCard k) (H : Good B (n + 1) k)
    (b : Ordinal.{u}) (hb : b < k) : ∃ a, b < a ∧ a < k ∧ InfCard a ∧ Good B n a := by
  classical
  have hkw : ω < k := lt_of_le_of_ne hk.1 fun h => good_omega B (h ▸ good_mono B (by omega) H)
  have hlim : Order.IsSuccLimit k := by
    rw [← hk.2]
    exact Cardinal.isSuccLimit_ord (by rw [← Cardinal.ord_le_ord, hk.2, Cardinal.ord_aleph0]; exact hk.1)
  have hg : ∀ a : Ordinal.{u}, ∃ g : Finset Ordinal.{u} → Bool, ¬ Good B n a →
      ∀ (j : J) (S : Ordinal.{u} → B j), hom S a g ⊓ (h^[n] (addTop S a)) a = ⊥ := by
    intro a
    by_cases h1 : Good B n a
    · exact ⟨fun _ => true, fun h2 => (h2 h1).elim⟩
    · unfold Good at h1
      push Not at h1
      obtain ⟨g, hg⟩ := h1
      exact ⟨g, fun _ => hg⟩
  choose g hg using hg
  let F : Finset Ordinal.{u} → Bool := fun t => if ht : t.Nonempty then g (t.max' ht) (t.erase (t.max' ht))
    else true
  have hF : ∀ (a : Ordinal.{u}) (t : Finset Ordinal.{u}), (∀ c ∈ t, c < a) → F (insert a t) = g a t := by
    intro a t ht
    have h1 : (insert a t).Nonempty := Finset.insert_nonempty _ _
    have h2 : (insert a t).max' h1 = a := by
      refine le_antisymm (Finset.max'_le _ _ _ fun c hc => ?_) (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact le_rfl
      · exact (ht c hc).le
    simp only [F, dif_pos h1, h2]
    rw [Finset.erase_insert fun h => lt_irrefl _ (ht a h)]
  obtain ⟨j, S, hr⟩ := H F
  set r := hom S k F ⊓ (h^[n + 1] (addTop S k)) k with hrd
  have hot : r ≤ otGe (h^[n] (addTop S k)) k k := by
    refine inf_le_right.trans ?_
    rw [Function.iterate_succ_apply']
    exact inf_le_right
  obtain ⟨a, hak, hne, hba⟩ : ∃ a < k, r ⊓ (h^[n] (addTop S k)) a ≠ ⊥ ∧ max b ω < a := by
    by_contra hcon
    push Not at hcon
    have h1 := ot_bdd _ hr hot fun d hd hne => Order.lt_succ_of_le (hcon d hd hne)
    exact absurd (hlim.succ_lt (max_lt hb hkw)) (not_lt.2 h1)
  have hgood : Good B n a := by
    by_contra hbad
    apply hne
    refine le_bot_iff.1 (le_trans (le_inf ?_ ?_) (hg a hbad j S).le)
    · refine le_iInf fun m => ?_
      have h1 : r ⊓ (h^[n] (addTop S k)) a ≤ ⨆ i, mono S k F (m + 1) i :=
        inf_le_left.trans (inf_le_left.trans (iInf_le _ (m + 1)))
      rw [← inf_eq_left.2 h1, inf_iSup_eq]
      refine iSup_mono fun i => le_iInf fun t => ?_
      rw [le_compl_iff_disjoint_right, disjoint_iff]
      by_contra hq
      have hat : a ∉ t.1 := fun h => lt_irrefl _ (t.2.2.1 a h)
      refine t.2.2.2 ?_
      rw [← hF a t.1 t.2.2.1]
      refine mono_use hq (inf_le_left.trans inf_le_right) (insert a t.1) ?_ ?_ ?_
      · rw [Finset.card_insert_of_notMem hat, t.2.1]
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact hak
        · exact (t.2.2.1 c hc).trans hak
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · refine (inf_le_left.trans (inf_le_left.trans inf_le_right)).trans ?_
          rw [← addTop_lt S hak]
          exact iter_le _ n _
        · exact inf_le_right.trans (iInf₂_le c hc)
    · refine inf_le_right.trans (iter_local (fun d hd => ?_) ?_ n).2
      · rw [addTop_lt S (hd.trans hak), addTop_lt S hd]
      · rw [addTop_self]; exact le_top
  exact ⟨a, (le_max_left _ _).trans_lt hba, hak,
    good_card B ((le_max_right _ _).trans_lt hba).le (good_mono B hn hgood), hgood⟩

end

section
/-- The set given by a function into the two element algebra. -/
def toS (X : Ordinal.{u} → Set PUnit.{u + 1}) : Set Ordinal.{u} := {a | PUnit.unit ∈ X a}

theorem lift_le_iff' {b : Ordinal.{u}} {τ : Ordinal.{u + 1}} :
    Ordinal.lift.{u + 1} b ≤ τ ↔ ∀ c < b, Ordinal.lift.{u + 1} c < τ := by
  constructor
  · exact fun h1 c hc => (Ordinal.lift_lt.2 hc).trans_le h1
  · intro h1
    by_contra hcon
    have hcon := not_le.1 hcon
    obtain ⟨c, rfl⟩ := Ordinal.mem_range_lift_of_le hcon.le
    exact lt_irrefl _ (h1 c (Ordinal.lift_lt.1 hcon))

theorem lt_type_iff (A : Set Ordinal.{u}) (a : Ordinal.{u}) (τ : Ordinal.{u + 1}) :
    τ < typeLT ↥(A ∩ Set.Iio a) ↔ ∃ d ∈ A, d < a ∧ τ ≤ typeLT ↥(A ∩ Set.Iio d) := by
  have key : ∀ d : ↥(A ∩ Set.Iio a), typein (· < · : ↥(A ∩ Set.Iio a) → ↥(A ∩ Set.Iio a) → Prop) d = typeLT ↥(A ∩ Set.Iio d.1) := by
    intro d
    let g : {x : ↥(A ∩ Set.Iio a) // x < d} ≃ ↥(A ∩ Set.Iio d.1) :=
      { toFun := fun x => ⟨x.1.1, x.1.2.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1, lt_trans (show x.1 < d.1 from x.2.2) (show d.1 < a from d.2.2)⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Ordinal.type_eq.2 ⟨⟨g, Iff.rfl⟩⟩
  constructor
  · intro h1
    obtain ⟨d, hd⟩ := typein_surj (· < · : ↥(A ∩ Set.Iio a) → ↥(A ∩ Set.Iio a) → Prop) h1
    exact ⟨d.1, d.2.1, d.2.2, by rw [← key, hd]⟩
  · rintro ⟨d, h1, h2, h3⟩
    rw [← key ⟨d, h1, h2⟩] at h3
    exact h3.trans_lt (typein_lt_type _ _)

theorem ot_set (X : Ordinal.{u} → Set PUnit.{u + 1}) (b : Ordinal.{u}) : ∀ a : Ordinal.{u},
    PUnit.unit ∈ otGe X b a ↔ Ordinal.lift.{u + 1} b ≤ typeLT ↥(toS X ∩ Set.Iio a) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro a
    rw [otGe_eq, lift_le_iff']
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, Set.inf_eq_inter,
      Set.mem_inter_iff]
    constructor
    · intro h1 c hc
      obtain ⟨d, h2, h3⟩ := h1 ⟨c, hc⟩
      exact (lt_type_iff _ _ _).2 ⟨d.1, h2, d.2, (ih c hc d.1).1 h3⟩
    · rintro h1 ⟨c, hc⟩
      obtain ⟨d, h2, h3, h4⟩ := (lt_type_iff _ _ _).1 (h1 c hc)
      exact ⟨⟨d, h3⟩, h2, (ih c hc d).2 h4⟩

theorem iso_iff (A : Set Ordinal.{u}) (a : Ordinal.{u}) :
    Nonempty (↥(A ∩ Set.Iio a) ≃o ↥(Set.Iio a)) ↔ Ordinal.lift.{u + 1} a ≤ typeLT ↥(A ∩ Set.Iio a) := by
  have h1 : typeLT ↥(Set.Iio a) = Ordinal.lift.{u + 1} a := by simp
  have h2 : typeLT ↥(A ∩ Set.Iio a) ≤ Ordinal.lift.{u + 1} a := by
    rw [← h1]
    exact Ordinal.type_le_iff'.2 ⟨⟨⟨fun x => ⟨x.1, x.2.2⟩, fun x y hxy =>
      Subtype.ext (congrArg (fun z : ↥(Set.Iio a) => z.1) hxy)⟩, Iff.rfl⟩⟩
  constructor
  · rintro ⟨g⟩
    rw [← h1]
    exact (Ordinal.type_eq.2 ⟨g.toRelIsoLT⟩).ge
  · intro h3
    obtain ⟨g⟩ := Ordinal.type_eq.1 ((le_antisymm h2 h3).trans h1.symm)
    exact ⟨OrderIso.ofRelIsoLT g⟩

theorem h_set (X : Ordinal.{u} → Set PUnit.{u + 1}) : toS (h X) = hSet (toS X) := by
  ext a
  show PUnit.unit ∈ X a ∧ PUnit.unit ∈ otGe X a a ↔ _ ∧ _
  rw [ot_set, iso_iff]
  exact Iff.rfl

theorem iter_set (X : Ordinal.{u} → Set PUnit.{u + 1}) (n : ℕ) : toS (h^[n] X) = hSet^[n] (toS X) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h_set, ih]

theorem ne_bot_unit (p : Set PUnit.{u + 1}) : p ≠ ⊥ ↔ PUnit.unit ∈ p :=
  Set.nonempty_iff_ne_empty.symm.trans ⟨fun ⟨x, hx⟩ => by cases x; exact hx, fun h => ⟨_, h⟩⟩

theorem top_set (S : Ordinal.{u} → Set PUnit.{u + 1}) (k : Ordinal.{u}) :
    toS (addTop S k) = (toS S ∩ Set.Iio k) ∪ {k} := by
  ext a
  show PUnit.unit ∈ addTop S k a ↔ _
  by_cases h1 : a = k
  · subst h1
    rw [addTop_self]
    exact ⟨fun _ => Or.inr rfl, fun _ => trivial⟩
  · by_cases h2 : a < k
    · rw [addTop_lt S h2]
      exact ⟨fun h => Or.inl ⟨h, h2⟩, fun h => h.elim (fun h => h.1) fun h => (h1 h).elim⟩
    · simp only [addTop, if_neg h1, if_neg h2]
      exact ⟨fun h => h.elim, fun h => h.elim (fun h => (h2 h.2).elim) fun h => (h1 h).elim⟩

theorem hom_set (S : Ordinal.{u} → Set PUnit.{u + 1}) (k : Ordinal.{u}) (f : Finset Ordinal.{u} → Bool) :
    PUnit.unit ∈ hom S k f ↔ ∀ m : ℕ, ∃ i, ∀ t : Finset Ordinal.{u}, t.card = m →
      (∀ a ∈ t, a ∈ toS S ∩ Set.Iio k) → f t = i := by
  simp only [hom, mono, Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    Set.mem_compl_iff]
  refine forall_congr' fun m => exists_congr fun i => ?_
  constructor
  · intro h1 t ht hs
    by_contra hne
    exact h1 ⟨t, ht, fun a ha => (hs a ha).2, hne⟩ fun a ha => (hs a ha).1
  · rintro h1 ⟨t, ht, htk, hne⟩ hs
    exact hne (h1 t ht fun a ha => ⟨hs a ha, htk a ha⟩)

theorem ramsey_iff (n : ℕ) (k : Ordinal.{u}) :
    Ramsey n k ↔ Good (fun _ : Unit => Set PUnit.{u + 1}) n k := by
  have key : ∀ (S : Ordinal.{u} → Set PUnit.{u + 1}) (f : Finset Ordinal.{u} → Bool),
      hom S k f ⊓ (h^[n] (addTop S k)) k ≠ ⊥ ↔ (∀ m : ℕ, ∃ i, ∀ t : Finset Ordinal.{u}, t.card = m →
      (∀ a ∈ t, a ∈ toS S ∩ Set.Iio k) → f t = i) ∧ k ∈ hSet^[n] ((toS S ∩ Set.Iio k) ∪ {k}) := by
    intro S f
    rw [ne_bot_unit, ← hom_set, ← top_set, ← iter_set]
    exact Iff.rfl
  constructor
  · intro H f
    obtain ⟨s, hs, h1, h2⟩ := H f
    refine ⟨(), fun a => {_x | a ∈ s}, (key _ f).2 ?_⟩
    have e : toS (fun a => {_x : PUnit.{u + 1} | a ∈ s}) ∩ Set.Iio k = s := by
      ext a
      exact ⟨fun h => h.1, fun h => ⟨h, hs h⟩⟩
    rw [e]
    exact ⟨h1, h2⟩
  · intro H f
    obtain ⟨j, S, h1⟩ := H f
    exact ⟨_, Set.inter_subset_right, (key S f).1 h1⟩

/-- The family of all complete Boolean algebras. -/
instance (j : Σ B : Type u, CompleteBooleanAlgebra B) : CompleteBooleanAlgebra j.1 := j.2

theorem vramsey_iff (n : ℕ) (k : Ordinal.{u}) :
    VRamsey n k ↔ Good (fun j : Σ B : Type u, CompleteBooleanAlgebra B => j.1) n k := by
  constructor
  · intro H f
    obtain ⟨B, i, S, h1⟩ := H f
    exact ⟨⟨B, i⟩, S, h1⟩
  · intro H f
    obtain ⟨⟨B, i⟩, S, h1⟩ := H f
    exact ⟨B, i, S, h1⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_351134.main := by
  refine ⟨fun n k hn hk H b hb => ?_, fun n k hn hk H b hb => ?_, fun n k => ⟨fun H => ?_, fun H => ?_⟩⟩
  · obtain ⟨a, h1, h2, h3, h4⟩ := good_step _ n k hn hk ((vramsey_iff _ _).1 H) b hb
    exact ⟨a, h1, h2, h3, (vramsey_iff _ _).2 h4⟩
  · obtain ⟨a, h1, h2, h3, h4⟩ := good_step _ n k hn hk ((ramsey_iff _ _).1 H) b hb
    exact ⟨a, h1, h2, h3, (ramsey_iff _ _).2 h4⟩
  · intro f
    obtain ⟨j, S, h1⟩ := (ramsey_iff _ _).1 H f
    exact ⟨_, _, S, h1⟩
  · exact (vramsey_iff _ _).2 (good_mono _ (Nat.le_succ n) ((vramsey_iff _ _).1 H))
