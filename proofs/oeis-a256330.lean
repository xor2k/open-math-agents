import OMAStatements.S_oeis_a256330
open OMA.S_oeis_a256330
open scoped BigOperators
namespace A256330
abbrev Match (n : ℕ) := {p : Equiv.Perm (Ends n) // IsMatching p}
abbrev Conn (n : ℕ) := {p : Equiv.Perm (Ends n) // IsMatching p ∧ (crossingGraph p).Connected}

def alt {α : Type*} [LinearOrder α] (f : α → α) (a b : α) : Prop :=
  (a < b ∧ b < f a ∧ f a < f b) ∨ (b < a ∧ a < f b ∧ f b < f a)

def Good {α : Type*} [LinearOrder α] (f : α → α) : Prop :=
  (∀ a, f (f a) = a ∧ f a ≠ a) ∧
  ∃ c : α → Bool, ∀ a b, alt f a b → c a ≠ c b

abbrev Left {α : Type*} [LinearOrder α] (f : α → α) := {a // a < f a}

def graph {α : Type*} [LinearOrder α] (f : α → α) : SimpleGraph (Left f) where
  Adj a b := alt f a.val b.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.1)⟩

def perm {α : Type*} (f : α → α) (h : ∀ a, f (f a) = a) : Equiv.Perm α :=
  ⟨f, f, h, h⟩

lemma alt_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → α} {g : β → β} {e : α → β} (he : StrictMono e)
    (hc : ∀ a, e (f a) = g (e a)) (a b : α) :
    alt g (e a) (e b) ↔ alt f a b := by
  simp only [alt, ← hc, he.lt_iff_lt]

def mapLeft {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → α} {g : β → β} {e : α → β} (he : StrictMono e)
    (hc : ∀ a, e (f a) = g (e a)) : graph f →g graph g where
  toFun a := ⟨e a.val, hc a.val ▸ he a.property⟩
  map_rel' := fun {a b} h => (alt_map he hc a.val b.val).2 h

lemma good_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → α} {g : β → β} {e : α → β} (he : StrictMono e)
    (hc : ∀ a, e (f a) = g (e a)) (hg : Good g) : Good f := by
  refine ⟨fun a => ⟨he.injective ?_, fun h => (hg.1 (e a)).2 ?_⟩, ?_⟩
  · rw [hc, hc, (hg.1 _).1]
  · rw [← hc, h]
  · obtain ⟨c, h⟩ := hg.2
    exact ⟨c ∘ e, fun a b hab => h _ _ ((alt_map he hc a b).2 hab)⟩

noncomputable def ordered {α : Type*} [LinearOrder α] [Fintype α]
    {m : ℕ} (h : Fintype.card α = m) : Fin m ≃o α := by
  let e := (Finset.univ : Finset α).orderIsoOfFin (by simpa using h)
  exact e.trans {
    toEquiv := ⟨Subtype.val, fun a => ⟨a, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
    map_rel_iff' := Iff.rfl }

lemma even_card {α : Type*} [LinearOrder α] [Fintype α] {f : α → α}
    (h : ∀ a, f (f a) = a ∧ f a ≠ a) :
    Fintype.card α = 2 * Nat.card (Left f) := by
  classical
  let e : Left f ≃ {a // ¬ a < f a} :=
    { toFun := fun a => ⟨f a, by rw [(h a).1]; exact not_lt_of_gt a.2⟩
      invFun := fun a => ⟨f a, by
        rw [(h a).1]
        exact lt_of_le_of_ne (le_of_not_gt a.2) (h a).2⟩
      left_inv := fun a => Subtype.ext (h a).1
      right_inv := fun a => Subtype.ext (h a).1 }
  rw [← Fintype.card_congr (Equiv.sumCompl (fun a => a < f a)),
    Fintype.card_sum, ← Fintype.card_congr e, Nat.card_eq_fintype_card, two_mul]

lemma reachable_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → α} {g : β → β} {e : α → β} (he : StrictMono e)
    (hc : ∀ a, e (f a) = g (e a)) {a b : Left f}
    (h : (graph f).Reachable a b) :
    (graph g).Reachable (mapLeft he hc a) (mapLeft he hc b) := by
  obtain ⟨w⟩ := h
  exact ⟨w.map (mapLeft he hc)⟩

lemma reach_closed {α : Type*} {G : SimpleGraph α} {P : α → Prop}
    (hstep : ∀ a b, G.Adj a b → P a → P b)
    {a b : α} (h : G.Reachable a b) : P a → P b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact id
  | cons h w ih => exact fun ha => ih (hstep _ _ h ha)

lemma pull_reach {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → α} {g : β → β} {e : α → β} (he : StrictMono e)
    (hc : ∀ a, e (f a) = g (e a))
    (hclosed : ∀ a : Left f, ∀ b : Left g, (graph g).Adj (mapLeft he hc a) b →
      ∃ c : Left f, mapLeft he hc c = b)
    {a b : Left f} (h : (graph g).Reachable (mapLeft he hc a) (mapLeft he hc b)) :
    (graph f).Reachable a b := by
  have H := reach_closed (G := graph g)
    (P := fun x => ∃ c : Left f, mapLeft he hc c = x ∧ (graph f).Reachable a c) ?_ h
    ⟨a, rfl, ⟨SimpleGraph.Walk.nil⟩⟩
  · obtain ⟨c, hc', hh⟩ := H
    have : c = b := Subtype.ext (he.injective (congrArg Subtype.val hc'))
    exact this ▸ hh
  · rintro x y hxy ⟨c, rfl, hac⟩
    obtain ⟨d, rfl⟩ := hclosed c y hxy
    exact ⟨d, rfl, hac.trans (SimpleGraph.Adj.reachable ((alt_map he hc _ _).1 hxy))⟩
section
variable {α : Type*} [LinearOrder α] {f : α → α}

lemma left_min (h : Good f) (a : α) : min a (f a) < f (min a (f a)) := by
  rcases lt_or_gt_of_ne (h.1 a).2 with ha | ha
  · rw [min_eq_right ha.le, (h.1 a).1]
    exact ha
  · rwa [min_eq_left ha.le]

def rootSet (h : Good f) (r : Left f) (a : α) : Prop :=
  (graph f).Reachable r ⟨min a (f a), left_min h a⟩

lemma root_left (h : Good f) (r a : Left f) :
    rootSet h r a ↔ (graph f).Reachable r a := by
  have E : (⟨min a.val (f a.val), left_min h a.val⟩ : Left f) = a :=
    Subtype.ext (min_eq_left a.2.le)
  unfold rootSet
  rw [E]

lemma root_inv (h : Good f) (r : Left f) (a : α) :
    rootSet h r (f a) ↔ rootSet h r a := by
  have E : (⟨min (f a) (f (f a)), left_min h (f a)⟩ : Left f) =
      ⟨min a (f a), left_min h a⟩ :=
    Subtype.ext (by change min (f a) (f (f a)) = min a (f a); rw [(h.1 a).1, min_comm])
  unfold rootSet
  rw [E]

lemma no_separator (h : Good f) (r : Left f) (hr : ∀ a : α, r.val ≤ a)
    {x : α} (hx : ¬ rootSet h r x) (hxy : x < f x) {z : α}
    (hz : rootSet h r z) : ¬ (x < z ∧ z < f x) := by
  let X : Left f := ⟨x, hxy⟩
  have outside : ∀ a : Left f, (graph f).Reachable r a →
      (x < a.val ∧ a.val < f x ↔ x < f a.val ∧ f a.val < f x) := by
    intro a ha
    have H : ¬ alt f a.val x := by
      intro hh
      exact hx ((root_left h r X).2 (ha.trans (SimpleGraph.Adj.reachable (G := graph f) (u := a) (v := X) hh)))
    have hne : a.val ≠ x := by
      intro E
      have H : a = X := Subtype.ext E
      exact hx ((root_left h r X).2 (H ▸ ha))
    have hne' : f a.val ≠ f x := fun E => hne (by
      have := congrArg f E
      rwa [(h.1 _).1, (h.1 _).1] at this)
    have al := a.property
    unfold alt at H
    constructor
    · intro hh
      exact ⟨lt_trans hh.1 al, lt_of_le_of_ne (le_of_not_gt (fun C => H (Or.inr ⟨hh.1, hh.2, C⟩))) hne'⟩
    · intro hh
      exact ⟨lt_of_le_of_ne (le_of_not_gt (fun C => H (Or.inl ⟨C, hh.1, hh.2⟩))) hne.symm,
        lt_trans al hh.2⟩
  have P : ∀ a : Left f, (graph f).Reachable r a →
      ¬ (x < a.val ∧ a.val < f x) := by
    intro a ha
    refine (reach_closed (G := graph f)
      (P := fun a => (graph f).Reachable r a ∧ ¬ (x < a.val ∧ a.val < f x)) ?_ ha
      ⟨⟨SimpleGraph.Walk.nil⟩, fun hh => (not_lt_of_ge (hr x)) hh.1⟩).2
    intro a b hab ha
    have hb := ha.1.trans hab.reachable
    refine ⟨hb, fun hh => ?_⟩
    have hh' := (outside b hb).1 hh
    change alt f a.val b.val at hab
    rcases hab with hab | hab
    · exact ha.2 ((outside a ha.1).2
        ⟨lt_trans hh.1 hab.2.1, lt_trans hab.2.2 hh'.2⟩)
    · exact ha.2 ⟨lt_trans hh.1 hab.1, lt_trans hab.2.1 hh'.2⟩
  let a : Left f := ⟨min z (f z), left_min h z⟩
  have ha : (graph f).Reachable r a := hz
  rcases le_total z (f z) with he | he
  · have E : a.val = z := min_eq_left he
    simpa only [E] using P a ha
  · have E : f a.val = z := by
      change f (min z (f z)) = z
      rw [min_eq_right he, (h.1 z).1]
    simpa only [E] using fun hh => P a ha ((outside a ha).2 hh)

end
def gapAt {α : Type*} [LinearOrder α] (C : α → Prop) (s x : α) : Prop :=
  s < x ∧ ∀ z, C z → z ≤ x → z ≤ s

lemma gap_exists {α : Type*} [LinearOrder α] [Fintype α] {C : α → Prop}
    (r : α) (hr : C r) (hmin : ∀ a, r ≤ a) (x : α) (hx : ¬ C x) :
    ∃ s, C s ∧ gapAt C s x := by
  classical
  let S := (Finset.univ : Finset α).filter (fun z => C z ∧ z ≤ x)
  have hn : S.Nonempty := ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, hmin x⟩⟩
  have hs := (Finset.mem_filter.1 (Finset.max'_mem S hn)).2
  exact ⟨S.max' hn, hs.1, lt_of_le_of_ne hs.2 (fun E => hx (E ▸ hs.1)),
    fun z hz hzx => Finset.le_max' S z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz, hzx⟩)⟩

lemma gap_inv {α : Type*} [LinearOrder α] {f : α → α}
    (h : Good f) (r : Left f) (hr : ∀ a : α, r.val ≤ a)
    {s x : α} (hs : rootSet h r s) (hx : gapAt (rootSet h r) s x) :
    gapAt (rootSet h r) s (f x) := by
  have hn : ¬ rootSet h r x := fun H => (not_le_of_gt hx.1) (hx.2 x H le_rfl)
  have hn' : ¬ rootSet h r (f x) := fun H => hn ((root_inv h r x).1 H)
  rcases lt_or_gt_of_ne (h.1 x).2 with hl | hl
  · have E := (h.1 x).1
    have H (z : α) (hz : rootSet h r z) (hle : z ≤ x) : z ≤ f x := by
      by_contra! hgt
      apply no_separator h r hr hn' (show f x < f (f x) by rwa [E]) hz
      exact ⟨hgt, lt_of_le_of_ne (E.symm ▸ hle) (fun ez => hn (by rwa [← E, ← ez]))⟩
    refine ⟨lt_of_le_of_ne (H s hs hx.1.le) (fun ez => hn' (ez ▸ hs)), ?_⟩
    exact fun z hz hle => hx.2 z hz (hle.trans hl.le)
  · refine ⟨hx.1.trans hl, fun z hz hle => ?_⟩
    apply hx.2 z hz
    by_contra! hgt
    exact no_separator h r hr hn hl hz
      ⟨hgt, lt_of_le_of_ne hle (fun ez => hn' (ez ▸ hz))⟩

abbrev Slots {k : ℕ} (t : Ends k → ℕ) := Σₗ i : Ends k, Fin (2 * t i + 1)

def core {k : ℕ} {t : Ends k → ℕ} (i : Ends k) : Slots t := ⟨i, 0⟩
def slot {k : ℕ} {t : Ends k → ℕ} (i : Ends k) (j : Ends (t i)) : Slots t := ⟨i, j.succ⟩

lemma core_mono {k : ℕ} {t : Ends k → ℕ} : StrictMono (@core k t) :=
  fun _ _ h => Sigma.Lex.lt_def.2 (Or.inl h)

lemma slot_mono {k : ℕ} {t : Ends k → ℕ} (i : Ends k) : StrictMono (slot (t := t) i) :=
  fun _ _ h => Sigma.Lex.lt_def.2 (Or.inr ⟨rfl, Fin.succ_lt_succ_iff.2 h⟩)

lemma slots_card {k : ℕ} (t : Ends k → ℕ) :
    Fintype.card (Slots t) = 2 * (k + ∑ i, t i) := by
  change Fintype.card (Σ i : Ends k, Fin (2 * t i + 1)) = _
  simp [Fintype.card_sigma, Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_add, add_comm]

lemma core_slot_lt {k : ℕ} {t : Ends k → ℕ} (i : Ends k) (j : Ends (t i)) :
    core (t := t) i < slot i j :=
  Sigma.Lex.lt_def.2 (Or.inr ⟨rfl, Fin.succ_pos _⟩)

lemma slot_core_lt {k : ℕ} {t : Ends k → ℕ} {i j : Ends k} (h : i < j)
    (a : Ends (t i)) : slot i a < core j := Sigma.Lex.lt_def.2 (Or.inl h)

lemma slots_cases {k : ℕ} {t : Ends k → ℕ} (P : Slots t → Prop)
    (hc : ∀ i, P (core i)) (hs : ∀ i j, P (slot i j)) : ∀ a, P a := by
  rintro ⟨i, j⟩
  exact Fin.cases (motive := fun j => P ⟨i, j⟩) (hc i) (hs i) j

lemma gaps_slots {k : ℕ} {t : Ends k → ℕ} (i : Ends k) (x : Slots t) :
    gapAt (fun z => ∃ a, core a = z) (core i) x ↔ ∃ j, slot i j = x := by
  refine slots_cases (fun x => _ ↔ ∃ j, slot i j = x) ?_ ?_ x
  · intro l
    constructor
    · intro h
      exact False.elim ((not_le_of_gt h.1) (h.2 _ ⟨l, rfl⟩ le_rfl))
    · rintro ⟨j, E⟩
      exact False.elim (by
        have hne : (⟨i, j.succ⟩ : Slots t).snd.val ≠ 0 := Nat.succ_ne_zero _
        apply hne
        exact congrArg (fun z : Slots t => z.snd.val) E)
  · intro l j
    constructor
    · intro h
      have A : l ≤ i := core_mono.le_iff_le.1 (h.2 _ ⟨l, rfl⟩ (core_slot_lt l j).le)
      have B : i ≤ l := le_of_not_gt (fun hl => (not_lt_of_gt (slot_core_lt hl j)) h.1)
      obtain rfl := le_antisymm B A
      exact ⟨j, rfl⟩
    · rintro ⟨a, E⟩
      rw [← E]
      refine ⟨core_slot_lt i a, ?_⟩
      rintro z ⟨b, rfl⟩ hb
      exact core_mono.monotone (le_of_not_gt (fun H => (not_le_of_gt (slot_core_lt H a)) hb))

noncomputable def assembly {α : Type*} [LinearOrder α] {k : ℕ} {t : Ends k → ℕ}
    (C : α → Prop) (ec : Ends k ≃o Subtype C)
    (eg : ∀ i, Ends (t i) ≃o {x // gapAt C (ec i).val x})
    (hex : ∀ x, ¬ C x → ∃ s, C s ∧ gapAt C s x) : Slots t ≃o α := by
  let e : Slots t → α := fun a => Fin.cases (motive := fun _ => α) (ec a.fst).val
    (fun j => (eg a.fst j).val) a.snd
  have Hc (i : Ends k) : e (core i) = (ec i).val := rfl
  have Hg (i : Ends k) (j : Ends (t i)) : e (slot i j) = (eg i j).val := rfl
  have cross (i j : Ends k) (hj : i < j) (x : α)
      (hx : gapAt C (ec i).val x) : x < (ec j).val := by
    exact lt_of_not_ge (fun H => (not_le_of_gt (ec.strictMono hj)) (hx.2 _ (ec j).2 H))
  have hm : StrictMono e := by
    intro a b
    refine slots_cases (fun a => a < b → e a < e b) ?_ ?_ a
    · intro i
      refine slots_cases (fun b => core i < b → e (core i) < e b) ?_ ?_ b
      · intro j h
        rw [Hc, Hc]
        exact ec.strictMono (core_mono.lt_iff_lt.1 h)
      · intro j l h
        rw [Hc, Hg]
        have hij : i ≤ j := le_of_not_gt (fun hij => (not_lt_of_gt (slot_core_lt hij l)) h)
        exact lt_of_le_of_lt (ec.monotone hij) (eg j l).2.1
    · intro i j
      refine slots_cases (fun b => slot i j < b → e (slot i j) < e b) ?_ ?_ b
      · intro l h
        rw [Hg, Hc]
        have hil : i < l := lt_of_not_ge (fun H =>
          (not_lt_of_ge ((core_mono.monotone H).trans (core_slot_lt i j).le)) h)
        exact cross i l hil _ (eg i j).2
      · intro l m h
        rw [Hg, Hg]
        rcases Sigma.Lex.lt_def.1 h with hil | ⟨hil, hh⟩
        · exact (cross i l hil _ (eg i j).2).trans (eg l m).2.1
        · change i = l at hil
          subst l
          exact (eg i).strictMono (slot_mono i |>.lt_iff_lt.1 h)
  have he : Function.Surjective e := by
    intro x
    classical
    by_cases hx : C x
    · obtain ⟨i, hi⟩ := ec.surjective ⟨x, hx⟩
      exact ⟨core i, congrArg Subtype.val hi⟩
    · obtain ⟨s, hs, hxs⟩ := hex x hx
      obtain ⟨i, hi⟩ := ec.surjective ⟨s, hs⟩
      have E : (ec i).val = s := congrArg Subtype.val hi
      obtain ⟨j, hj⟩ := (eg i).surjective ⟨x, E.symm ▸ hxs⟩
      exact ⟨slot i j, congrArg Subtype.val hj⟩
  exact { toEquiv := Equiv.ofBijective e ⟨hm.injective, he⟩
          map_rel_iff' := hm.le_iff_le }

lemma assembly_core {α : Type*} [LinearOrder α] {k : ℕ} {t : Ends k → ℕ}
    {C : α → Prop} (ec : Ends k ≃o Subtype C)
    (eg : ∀ i, Ends (t i) ≃o {x // gapAt C (ec i).val x}) (hex) (i : Ends k) :
    assembly C ec eg hex (core i) = (ec i).val := rfl

lemma assembly_slot {α : Type*} [LinearOrder α] {k : ℕ} {t : Ends k → ℕ}
    {C : α → Prop} (ec : Ends k ≃o Subtype C)
    (eg : ∀ i, Ends (t i) ≃o {x // gapAt C (ec i).val x}) (hex) (i : Ends k) (j : Ends (t i)) :
    assembly C ec eg hex (slot i j) = (eg i j).val := rfl
def glue {k : ℕ} {t : Ends k → ℕ} (p : Ends k → Ends k)
    (q : ∀ i, Ends (t i) → Ends (t i)) (x : Slots t) : Slots t :=
  Fin.cases (motive := fun _ => Slots t) (core (p x.fst)) (fun j => slot x.fst (q x.fst j)) x.snd

lemma in_slot {k : ℕ} {t : Ends k → ℕ} (i : Ends k) (a b : Ends (t i))
    {z : Slots t} (ha : slot i a < z) (hb : z < slot i b) : ∃ j, slot i j = z := by
  refine slots_cases (fun z => slot i a < z → z < slot i b → ∃ j, slot i j = z) ?_ ?_ z ha hb
  · intro l h₁ h₂
    have H : i < l := lt_of_not_ge (fun H =>
      (not_lt_of_ge ((core_mono.monotone H).trans (core_slot_lt i a).le)) h₁)
    exact False.elim ((not_lt_of_gt (Sigma.Lex.lt_def.2 (Or.inl H))) h₂)
  · intro l j h₁ h₂
    have H₁ : i ≤ l := (Sigma.Lex.lt_def.1 h₁).elim le_of_lt (fun H => H.1.le)
    have H₂ : l ≤ i := (Sigma.Lex.lt_def.1 h₂).elim le_of_lt (fun H => H.1.le)
    cases le_antisymm H₁ H₂
    exact ⟨j, rfl⟩

lemma core_ne_slot {k : ℕ} {t : Ends k → ℕ} {i l : Ends k} {a : Ends (t i)} :
    core (t := t) l ≠ slot i a := by
  intro E
  exact Nat.succ_ne_zero _ (congrArg (fun z : Slots t => z.snd.val) E.symm)

lemma glue_no_alt {k : ℕ} {t : Ends k → ℕ} (p : Ends k → Ends k)
    (q : ∀ i, Ends (t i) → Ends (t i)) (i : Ends k) (a : Ends (t i)) (z : Slots t)
    (h : alt (glue p q) (slot i a) z) :
    (∃ j, slot i j = z) ∨ ∃ j, slot i j = glue p q z := by
  rcases h with h | h
  · exact Or.inl (in_slot i a (q i a) h.1 h.2.1)
  · exact Or.inr (in_slot i a (q i a) h.2.1 h.2.2)

lemma glue_core_comm {k : ℕ} {t : Ends k → ℕ} (p : Ends k → Ends k)
    (q : ∀ i, Ends (t i) → Ends (t i)) (i : Ends k) :
    core (p i) = glue p q (core i) := rfl

lemma glue_slot_comm {k : ℕ} {t : Ends k → ℕ} (p : Ends k → Ends k)
    (q : ∀ i, Ends (t i) → Ends (t i)) (i : Ends k) (j : Ends (t i)) :
    slot i (q i j) = glue p q (slot i j) := rfl

lemma glue_closed {k : ℕ} {t : Ends k → ℕ} (p : Ends k → Ends k)
    (q : ∀ i, Ends (t i) → Ends (t i)) (a : Left p) (b : Left (glue p q))
    (h : (graph (glue p q)).Adj (mapLeft core_mono (glue_core_comm p q) a) b) :
    ∃ c : Left p, mapLeft core_mono (glue_core_comm p q) c = b := by
  have H : ∃ i, core i = b.val := by
    refine slots_cases (fun x => alt (glue p q) (core a.val) x → ∃ i, core i = x) ?_ ?_ _ h
    · exact fun i _ => ⟨i, rfl⟩
    · intro i j hh
      rcases glue_no_alt p q i j _ hh.symm with ⟨l, E⟩ | ⟨l, E⟩
      · exact False.elim (core_ne_slot E.symm)
      · exact False.elim (core_ne_slot E.symm)
  obtain ⟨i, hi⟩ := H
  have hb : core (t := t) i < core (p i) := by
    rw [glue_core_comm, hi]
    exact b.2
  exact ⟨⟨i, core_mono.lt_iff_lt.1 hb⟩, Subtype.ext hi⟩

lemma glue_good {k : ℕ} {t : Ends k → ℕ} {p : Ends k → Ends k}
    {q : ∀ i, Ends (t i) → Ends (t i)} (hp : Good p) (hq : ∀ i, Good (q i)) :
    Good (glue p q) := by
  classical
  obtain ⟨c, hc⟩ := hp.2
  choose d hd using fun i => (hq i).2
  let color : Slots t → Bool := fun x =>
    Fin.cases (motive := fun _ => Bool) (c x.fst) (d x.fst) x.snd
  refine ⟨slots_cases _ ?_ ?_, ⟨color, ?_⟩⟩
  · intro i
    exact ⟨congrArg core (hp.1 i).1, fun h => (hp.1 i).2 (core_mono.injective h)⟩
  · intro i j
    exact ⟨congrArg (slot i) (hq i |>.1 j).1, fun h => (hq i |>.1 j).2 ((slot_mono i).injective h)⟩
  · intro x y
    refine slots_cases (fun x => alt (glue p q) x y → color x ≠ color y) ?_ ?_ x
    · intro i
      refine slots_cases (fun y => alt (glue p q) (core i) y → color (core i) ≠ color y) ?_ ?_ y
      · exact fun l h => hc i l ((alt_map core_mono (glue_core_comm p q) i l).1 h)
      · intro l j h
        rcases glue_no_alt p q l j _ h.symm with ⟨a, E⟩ | ⟨a, E⟩
        · exact False.elim (core_ne_slot E.symm)
        · exact False.elim (core_ne_slot E.symm)
    · intro i j h
      have H : ∃ a, slot i a = y := by
        rcases glue_no_alt p q i j y h with H | ⟨a, ha⟩
        · exact H
        · refine slots_cases (fun y => slot i a = glue p q y → ∃ b, slot i b = y) ?_ ?_ y ha
          · exact fun _ h => False.elim (core_ne_slot h.symm)
          · intro l b hb
            have E : i = l := congrArg Sigma.fst hb
            subst l
            exact ⟨b, rfl⟩
      obtain ⟨a, rfl⟩ := H
      exact hd i j a ((alt_map (slot_mono i) (glue_slot_comm p q i) j a).1 h)

lemma root_image {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → α} {g : β → β} {e : α → β} (he : StrictMono e)
    (hc : ∀ a, e (f a) = g (e a))
    (hclosed : ∀ a : Left f, ∀ b : Left g, (graph g).Adj (mapLeft he hc a) b →
      ∃ c : Left f, mapLeft he hc c = b)
    (hg : Good g) (hf : Good f) (hcon : (graph f).Connected) (r : Left f) (x : β) :
    rootSet hg (mapLeft he hc r) x ↔ ∃ a, e a = x := by
  constructor
  · intro h
    have H := reach_closed (G := graph g) (P := fun b => ∃ a, mapLeft he hc a = b)
      (by rintro _ b hab ⟨a, rfl⟩; exact hclosed a b hab) h ⟨r, rfl⟩
    obtain ⟨a, ha⟩ := H
    have E : e a.val = min x (g x) := congrArg Subtype.val ha
    rcases le_total x (g x) with hx | hx
    · exact ⟨a.val, E.trans (min_eq_left hx)⟩
    · exact ⟨f a.val, by rw [hc, E, min_eq_right hx, (hg.1 x).1]⟩
  · rintro ⟨a, rfl⟩
    let b : Left f := ⟨min a (f a), left_min hf a⟩
    have E : (mapLeft he hc b).val = min (e a) (g (e a)) := by
      change e (min a (f a)) = _
      rw [he.monotone.map_min, hc]
    change (graph g).Reachable (mapLeft he hc r) ⟨_, left_min hg _⟩
    rw [← (Subtype.ext E : mapLeft he hc b = ⟨_, left_min hg _⟩)]
    exact reachable_map he hc (hcon.preconnected r b)
lemma order_unique {α β : Type*} [LinearOrder α] [LinearOrder β] [Fintype α]
    (e d : α ≃o β) : e = d := by
  classical
  by_contra hn
  let S := (Finset.univ : Finset α).filter (fun a => e a ≠ d a)
  have he : S.Nonempty := by
    by_contra h
    apply hn
    ext a
    by_contra H
    exact h ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, H⟩⟩
  let a := S.min' he
  have ha := (Finset.mem_filter.1 (Finset.min'_mem S he)).2
  have H (b : α) (hb : b < a) : e b = d b := by
    by_contra hn
    exact (not_le_of_gt hb) (Finset.min'_le S b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩))
  rcases lt_or_gt_of_ne ha with h | h
  · obtain ⟨b, hb⟩ := d.surjective (e a)
    have hba : b < a := d.lt_iff_lt.1 (hb.symm ▸ h)
    exact (ne_of_lt (e.strictMono hba)) ((H b hba).trans hb)
  · obtain ⟨b, hb⟩ := e.surjective (d a)
    have hba : b < a := e.lt_iff_lt.1 (hb.symm ▸ h)
    exact (ne_of_lt (d.strictMono hba)) ((H b hba).symm.trans hb)

def restrict {α : Type*} {C : α → Prop} (f : α → α) (h : ∀ a, C a → C (f a))
    (x : Subtype C) : Subtype C := ⟨f x, h x x.2⟩

lemma restrict_good {α : Type*} [LinearOrder α] {C : α → Prop} {f : α → α}
    (h : ∀ a, C a → C (f a)) (hf : Good f) : Good (restrict f h) :=
  good_map (e := Subtype.val) (fun _ _ h => h) (fun _ => rfl) hf

def normalize {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (f : β → β) (a : α) : α := e.symm (f (e a))

lemma norm_comm {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (f : β → β) (a : α) :
    e (normalize e f a) = f (e a) := e.apply_symm_apply _

def asMatch {n : ℕ} (f : Ends n → Ends n) (h : Good f) : Match n :=
  ⟨perm f (fun a => (h.1 a).1), h⟩

lemma map_eq {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → α}
    {g : β → β} (e : α ≃o β) (h : ∀ a, e (f a) = g (e a)) (b : β) :
    normalize e.symm f b = g b := by
  obtain ⟨a, rfl⟩ := e.surjective b
  simp only [normalize, OrderIso.symm_symm, e.symm_apply_apply, h]

def first (n : ℕ) (hn : 0 < n) : Ends n := ⟨0, by omega⟩

lemma first_min (n : ℕ) (hn : 0 < n) (a : Ends n) : first n hn ≤ a := Nat.zero_le _

def firstLeft {n : ℕ} {f : Ends n → Ends n} (hn : 0 < n) (hf : Good f) : Left f :=
  ⟨first n hn, lt_of_le_of_ne (first_min n hn _) (hf.1 _).2.symm⟩

def Data (n : ℕ) :=
  Σ k : Fin (n + 1), Σ t : Ends k.val → Fin (n + 1),
    {v : Conn k.val × (∀ i, Match (t i).val) // k.val ≠ 0 ∧ (∑ i, (t i).val) = n - k.val}

lemma data_size {n : ℕ} {k : Fin (n + 1)} {t : Ends k.val → Fin (n + 1)}
    (h : (∑ i, (t i).val) = n - k.val) :
    Fintype.card (Slots (fun i => (t i).val)) = 2 * n := by
  rw [slots_card, h]
  have := k.isLt
  omega

noncomputable def standard {n : ℕ} {k : Fin (n + 1)} {t : Ends k.val → Fin (n + 1)}
    (h : (∑ i, (t i).val) = n - k.val) : Slots (fun i => (t i).val) ≃o Ends n :=
  (ordered (data_size h)).symm

noncomputable def assembleMatch {n k : ℕ} {t : Ends k → ℕ} (e : Slots t ≃o Ends n)
    (p : Conn k) (q : ∀ i, Match (t i)) : Match n :=
  asMatch _ (good_map e.symm.strictMono (norm_comm e.symm _) (glue_good p.2.1 (fun i => (q i).2)))

noncomputable def forward {n : ℕ} (d : Data n) : Match n :=
  assembleMatch (standard d.2.2.2.2) d.2.2.1.1 d.2.2.1.2

lemma connected_restriction {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → α} {g : β → β} {e : α → β} (he : StrictMono e)
    (hc : ∀ a, e (f a) = g (e a)) (hg : Good g) (r : Left g)
    (hrange : ∀ x, rootSet hg r x ↔ ∃ a, e a = x) : (graph f).Connected := by
  have H (b : Left g) (hb : (graph g).Reachable r b) :
      ∃ a : Left f, mapLeft he hc a = b := by
    obtain ⟨a, ha⟩ := (hrange b.val).1 ((root_left hg r b).2 hb)
    have hlt : e a < e (f a) := by rw [hc, ha]; exact b.2
    exact ⟨⟨a, he.lt_iff_lt.1 hlt⟩, Subtype.ext ha⟩
  obtain ⟨ar, har⟩ := H r ⟨SimpleGraph.Walk.nil⟩
  haveI : Nonempty (Left f) := ⟨ar⟩
  have R (a : Left f) : (graph g).Reachable r (mapLeft he hc a) :=
    (root_left hg r _).1 ((hrange (e a.val)).2 ⟨a.val, rfl⟩)
  exact SimpleGraph.Connected.mk
    (fun a b => pull_reach he hc (fun c d hcd => H d ((R c).trans hcd.reachable))
      ((R a).symm.trans (R b)))

lemma forward_surj {n : ℕ} (hn : 0 < n) : Function.Surjective (@forward n) := by
  classical
  intro p
  let f : Ends n → Ends n := p.val
  have hf : Good f := p.2
  let r := firstLeft hn hf
  let C := rootSet hf r
  have hr : C r.val := (root_left hf r r).2 ⟨SimpleGraph.Walk.nil⟩
  have hC : ∀ a, C a → C (f a) := fun a => (root_inv hf r a).2
  let fC := restrict f hC
  have hfC : Good fC := restrict_good hC hf
  let k := Nat.card (Left fC)
  let ec : Ends k ≃o Subtype C := ordered (even_card hfC.1)
  have hec : ∀ a, (ec (normalize ec fC a)).val = f (ec a).val :=
    fun a => congrArg Subtype.val (norm_comm ec fC a)
  let pc := normalize ec fC
  have hpc : Good pc := good_map ec.strictMono (norm_comm ec fC) hfC
  have Hconn : (graph pc).Connected :=
    connected_restriction (e := fun a => (ec a).val) (fun _ _ h => ec.strictMono h)
      hec hf r (fun x => ⟨fun hx => ⟨ec.symm ⟨x, hx⟩, congrArg Subtype.val (ec.apply_symm_apply _)⟩,
        fun ⟨a, ha⟩ => ha ▸ (ec a).2⟩)
  let G (i : Ends k) := gapAt C (ec i).val
  have hg (i : Ends k) : ∀ a, G i a → G i (f a) :=
    fun _ ha => gap_inv hf r (first_min n hn) (ec i).2 ha
  let fg (i : Ends k) := restrict f (hg i)
  have hfg (i : Ends k) : Good (fg i) := restrict_good (hg i) hf
  let t (i : Ends k) := Nat.card (Left (fg i))
  let eg (i : Ends k) : Ends (t i) ≃o Subtype (G i) := ordered (even_card (hfg i).1)
  let qg (i : Ends k) := normalize (eg i) (fg i)
  have hqg (i : Ends k) : Good (qg i) := good_map (eg i).strictMono (norm_comm (eg i) (fg i)) (hfg i)
  let e : Slots t ≃o Ends n := assembly C ec eg (fun x hx => gap_exists r.val hr (first_min n hn) x hx)
  have he1 (a : Ends k) : e (core a) = (ec a).val := rfl
  have he2 (i : Ends k) (a : Ends (t i)) : e (slot i a) = (eg i a).val := rfl
  have hsize := Fintype.card_congr e.toEquiv
  rw [slots_card] at hsize
  change 2 * (k + ∑ i, t i) = Fintype.card (Fin (2 * n)) at hsize
  rw [Fintype.card_fin] at hsize
  have hk : k < n + 1 := by omega
  have hk0 : k ≠ 0 := by
    have := (ec.symm ⟨r.val, hr⟩).isLt
    omega
  have ht (i : Ends k) : t i < n + 1 := by
    have H : t i ≤ ∑ j, t j := Finset.single_le_sum (fun (j : Ends k) _ => Nat.zero_le (t j)) (Finset.mem_univ i)
    omega
  let k' : Fin (n + 1) := ⟨k, hk⟩
  let t' : Ends k'.val → Fin (n + 1) := fun i => ⟨t i, ht i⟩
  have hsum : (∑ i, (t' i).val) = n - k'.val := by
    change (∑ i, t i) = n - k
    omega
  let cp : Conn k := ⟨(asMatch pc hpc).val, hpc, Hconn⟩
  let gp (i : Ends k) : Match (t i) := asMatch (qg i) (hqg i)
  refine ⟨⟨k', t', ⟨(cp, gp), hk0, hsum⟩⟩, ?_⟩
  change assembleMatch (standard hsum) cp gp = p
  rw [order_unique (standard hsum) e]
  apply Subtype.ext
  apply Equiv.ext
  apply map_eq
  refine slots_cases (fun a => e (glue pc qg a) = f (e a)) ?_ ?_
  · intro a
    exact (he1 (pc a)).trans (hec a)
  · intro i j
    exact (he2 i (qg i j)).trans (congrArg Subtype.val (norm_comm (eg i) (fg i) j))
lemma assemble_comm {n k : ℕ} {t : Ends k → ℕ} (e : Slots t ≃o Ends n)
    (p : Conn k) (q : ∀ i, Match (t i)) (x : Slots t) :
    e (glue p.val (fun i => (q i).val) x) = (assembleMatch e p q).val (e x) := by
  change _ = e (glue p.val (fun i => (q i).val) (e.symm (e x)))
  rw [e.symm_apply_apply]

lemma assemble_core {n k : ℕ} {t : Ends k → ℕ} (e : Slots t ≃o Ends n)
    (p : Conn k) (q : ∀ i, Match (t i)) (hk : 0 < k) (hn : 0 < n) (x : Ends n) :
    rootSet (assembleMatch e p q).2 (firstLeft hn (assembleMatch e p q).2) x ↔
      ∃ i, e (core i) = x := by
  let f : Slots t → Slots t := glue p.val (fun i => (q i).val)
  let g : Ends n → Ends n := (assembleMatch e p q).val
  have hc : ∀ i, e (core (p.val i)) = g (e (core i)) := fun i => assemble_comm e p q (core i)
  have he : StrictMono (fun i => e (core i)) := e.strictMono.comp core_mono
  have hclosed (a : Left p.val) (b : Left g)
      (hab : (graph g).Adj (mapLeft he hc a) b) :
      ∃ c : Left p.val, mapLeft he hc c = b := by
    let y := e.symm b.val
    have hy : e y = b.val := e.apply_symm_apply _
    have hlt : y < f y := by
      apply e.lt_iff_lt.1
      rw [assemble_comm e p q, hy]
      exact b.2
    have E : alt g (e (core a.val)) (e y) := by
      rw [hy]
      exact hab
    obtain ⟨c, h⟩ := glue_closed p.val (fun i => (q i).val) a ⟨y, hlt⟩
      ((alt_map e.strictMono (assemble_comm e p q) _ _).1 E)
    exact ⟨c, Subtype.ext ((congrArg e (congrArg Subtype.val h)).trans hy)⟩
  let r := firstLeft hk p.2.1
  have hr : mapLeft he hc r = firstLeft hn (assembleMatch e p q).2 := by
    apply Subtype.ext
    apply le_antisymm _ (first_min n hn _)
    change e (core (first k hk)) ≤ first n hn
    obtain ⟨z, hz⟩ := e.surjective (first n hn)
    rw [← hz]
    apply e.monotone
    refine slots_cases (fun z => core (first k hk) ≤ z) ?_ ?_ z
    · exact fun i => core_mono.monotone (first_min k hk i)
    · exact fun i j => (core_mono.monotone (first_min k hk i)).trans (core_slot_lt i j).le
  rw [← hr]
  exact root_image he hc hclosed (assembleMatch e p q).2 p.2.1 p.2.2 r x

noncomputable def imageOrder {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α → β) (h : StrictMono e) (C : β → Prop) (hC : ∀ x, C x ↔ ∃ a, e a = x) :
    α ≃o Subtype C :=
  { toEquiv := Equiv.ofBijective (fun a => ⟨e a, (hC _).2 ⟨a, rfl⟩⟩)
      ⟨fun _ _ H => h.injective (congrArg Subtype.val H),
        fun x => let ⟨a, ha⟩ := (hC x).1 x.2; ⟨a, Subtype.ext ha⟩⟩
    map_rel_iff' := h.le_iff_le }

lemma gaps_image {n k : ℕ} {t : Ends k → ℕ} (e : Slots t ≃o Ends n)
    (C : Ends n → Prop) (H : ∀ x, C x ↔ ∃ i, e (core i) = x) (i : Ends k) (x : Ends n) :
    gapAt C (e (core i)) x ↔ ∃ j, e (slot i j) = x := by
  obtain ⟨a, rfl⟩ := e.surjective x
  have E : gapAt C (e (core i)) (e a) ↔ gapAt (fun z => ∃ j, core j = z) (core i) a := by
    constructor
    · intro h
      refine ⟨e.lt_iff_lt.1 h.1, ?_⟩
      rintro _ ⟨j, rfl⟩ hj
      exact e.le_iff_le.1 (h.2 _ ((H _).2 ⟨j, rfl⟩) (e.monotone hj))
    · intro h
      refine ⟨e.strictMono h.1, ?_⟩
      intro z hz hza
      obtain ⟨j, rfl⟩ := (H _).1 hz
      exact e.monotone (h.2 _ ⟨j, rfl⟩ (e.le_iff_le.1 hza))
  rw [E, gaps_slots]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, congrArg e hj⟩, fun ⟨j, hj⟩ => ⟨j, e.injective hj⟩⟩

lemma forward_inj {n : ℕ} (hn : 0 < n) : Function.Injective (@forward n) := by
  rintro ⟨k, t, ⟨⟨p, q⟩, hk, hs⟩⟩ ⟨l, u, ⟨⟨p', q'⟩, hl, hs'⟩⟩ E
  let C := rootSet (assembleMatch (standard hs) p q).2
    (firstLeft hn (assembleMatch (standard hs) p q).2)
  have E' : assembleMatch (standard hs) p q = assembleMatch (standard hs') p' q' := E
  have H (x : Ends n) : C x ↔ ∃ i, standard hs (core i) = x :=
    assemble_core _ _ _ (Nat.pos_of_ne_zero hk) hn x
  have H' (x : Ends n) : C x ↔ ∃ i, standard hs' (core i) = x := by
    unfold C
    rw [E']
    exact assemble_core _ _ _ (Nat.pos_of_ne_zero hl) hn x
  let ec := imageOrder _ ((standard hs).strictMono.comp core_mono) C H
  let ec' := imageOrder _ ((standard hs').strictMono.comp core_mono) C H'
  have he := Fintype.card_congr (ec.trans ec'.symm).toEquiv
  simp only [Ends, Fintype.card_fin] at he
  have kl : k = l := Fin.ext (by omega)
  subst l
  have ecEq : ec = ec' := order_unique _ _
  have T (i : Ends k.val) : t i = u i := by
    have Ei : standard hs (core i) = standard hs' (core i) :=
      congrArg (fun z : Ends k.val ≃o Subtype C => (z i).val) ecEq
    let P := gapAt C (standard hs (core i))
    have J := gaps_image (standard hs) C H i
    have J' (x : Ends n) : P x ↔ ∃ j, standard hs' (slot i j) = x := by
      unfold P
      rw [Ei]
      exact gaps_image (standard hs') C H' i x
    let es := imageOrder _ ((standard hs).strictMono.comp (slot_mono i)) P J
    let es' := imageOrder _ ((standard hs').strictMono.comp (slot_mono i)) P J'
    have h := Fintype.card_congr (es.trans es'.symm).toEquiv
    simp only [Ends, Fintype.card_fin] at h
    exact Fin.ext (by omega)
  have tu := funext T
  subst u
  have hp : p = p' := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply (core_mono (t := fun i => (t i).val)).injective
    apply (standard hs).injective
    exact (assemble_comm (standard hs) p q (core i)).trans
      ((congrArg (fun m : Match n => m.val (standard hs (core i))) E').trans
        (assemble_comm (standard hs) p' q' (core i)).symm)
  have hq : q = q' := by
    funext i
    apply Subtype.ext
    apply Equiv.ext
    intro j
    apply (slot_mono (t := fun i => (t i).val) i).injective
    apply (standard hs).injective
    exact (assemble_comm (standard hs) p q (slot i j)).trans
      ((congrArg (fun m : Match n => m.val (standard hs (slot i j))) E').trans
        (assemble_comm (standard hs) p' q' (slot i j)).symm)
  subst p'
  subst q'
  rfl

lemma data_card (n : ℕ) :
    Nat.card (Data n) = ∑ k : Fin (n + 1),
      (if k.val = 0 then 0 else connectedCount k.val *
        ∑ t : Ends k.val → Fin (n + 1),
          (if (∑ i, (t i).val) = n - k.val then ∏ i, count (t i).val else 0)) := by
  classical
  unfold Data
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.card_sigma]
  by_cases hk : k.val = 0
  · rw [if_pos hk]
    apply Finset.sum_eq_zero
    intro t _
    haveI : IsEmpty {v : Conn k.val × (∀ i, Match (t i).val) //
        k.val ≠ 0 ∧ (∑ i, (t i).val) = n - k.val} := ⟨fun v => v.2.1 hk⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
  · rw [if_neg hk, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : (∑ i, (t i).val) = n - k.val
    · rw [if_pos ht]
      let e : {v : Conn k.val × (∀ i, Match (t i).val) //
          k.val ≠ 0 ∧ (∑ i, (t i).val) = n - k.val} ≃
          Conn k.val × (∀ i, Match (t i).val) :=
        ⟨Subtype.val, fun v => ⟨v, hk, ht⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_pi]
      rfl
    · rw [if_neg ht, mul_zero]
      haveI : IsEmpty {v : Conn k.val × (∀ i, Match (t i).val) //
          k.val ≠ 0 ∧ (∑ i, (t i).val) = n - k.val} := ⟨fun v => ht v.2.2⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
def goodDec {m : ℕ} (f : Fin m → Fin m) : Decidable (Good f) := by
  unfold Good alt
  infer_instance

noncomputable def matchFun (n : ℕ) : Match n ≃ {f : Ends n → Ends n // Good f} where
  toFun p := ⟨p.val, p.2⟩
  invFun f := ⟨perm f.val (fun a => (f.2.1 a).1), f.2⟩
  left_inv p := Subtype.ext (Equiv.ext (fun _ => rfl))
  right_inv _ := rfl

instance goodInst {m : ℕ} (f : Fin m → Fin m) : Decidable (Good f) := goodDec f

lemma count_filter (n : ℕ) :
    count n = (Finset.univ.filter (Good (α := Ends n))).card := by
  rw [count, Nat.card_congr (matchFun n), Nat.card_eq_fintype_card, Fintype.card_subtype]

def candidates : Finset (Fin 6 → Fin 6) :=
  {![1, 0, 3, 2, 5, 4],
    ![1, 0, 4, 5, 2, 3],
    ![1, 0, 5, 4, 3, 2],
    ![2, 3, 0, 1, 5, 4],
    ![2, 4, 0, 5, 1, 3],
    ![2, 5, 0, 4, 3, 1],
    ![3, 2, 1, 0, 5, 4],
    ![3, 4, 5, 0, 1, 2],
    ![3, 5, 4, 0, 2, 1],
    ![4, 2, 1, 5, 0, 3],
    ![4, 3, 5, 1, 0, 2],
    ![4, 5, 3, 2, 0, 1],
    ![5, 2, 1, 4, 3, 0],
    ![5, 3, 4, 1, 2, 0],
    ![5, 4, 3, 2, 1, 0]}

set_option maxHeartbeats 0 in
lemma candidate_complete (f : Fin 6 → Fin 6) (hf : Good f) : f ∈ candidates := by
  generalize h0 : f 0 = a
  fin_cases a
  · exact False.elim ((hf.1 0).2 h0)
  · have h1 : f 1 = 0 := by
      have H := (hf.1 (0 : Fin 6)).1
      rwa [h0] at H
    generalize h2 : f 2 = a
    fin_cases a
    · have H := (hf.1 (2 : Fin 6)).1
      rw [h2] at H
      have E : (1 : Fin 6) = 2 := h0.symm.trans H
      exact False.elim ((by decide : (1 : Fin 6) ≠ 2) E)
    · have H := (hf.1 (2 : Fin 6)).1
      rw [h2] at H
      have E : (0 : Fin 6) = 2 := h1.symm.trans H
      exact False.elim ((by decide : (0 : Fin 6) ≠ 2) E)
    · exact False.elim ((hf.1 2).2 h2)
    · have h3 : f 3 = 2 := by
        have H := (hf.1 (2 : Fin 6)).1
        rwa [h2] at H
      generalize h4 : f 4 = a
      fin_cases a
      · have H := (hf.1 (4 : Fin 6)).1
        rw [h4] at H
        have E : (1 : Fin 6) = 4 := h0.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 4) E)
      · have H := (hf.1 (4 : Fin 6)).1
        rw [h4] at H
        have E : (0 : Fin 6) = 4 := h1.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 4) E)
      · have H := (hf.1 (4 : Fin 6)).1
        rw [h4] at H
        have E : (3 : Fin 6) = 4 := h2.symm.trans H
        exact False.elim ((by decide : (3 : Fin 6) ≠ 4) E)
      · have H := (hf.1 (4 : Fin 6)).1
        rw [h4] at H
        have E : (2 : Fin 6) = 4 := h3.symm.trans H
        exact False.elim ((by decide : (2 : Fin 6) ≠ 4) E)
      · exact False.elim ((hf.1 4).2 h4)
      · have h5 : f 5 = 4 := by
          have H := (hf.1 (4 : Fin 6)).1
          rwa [h4] at H
        have E : f = ![1, 0, 3, 2, 5, 4] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
        rw [E]
        simp [candidates]
    · have h4 : f 4 = 2 := by
        have H := (hf.1 (2 : Fin 6)).1
        rwa [h2] at H
      generalize h3 : f 3 = a
      fin_cases a
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (1 : Fin 6) = 3 := h0.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 3) E)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (0 : Fin 6) = 3 := h1.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 3) E)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (4 : Fin 6) = 3 := h2.symm.trans H
        exact False.elim ((by decide : (4 : Fin 6) ≠ 3) E)
      · exact False.elim ((hf.1 3).2 h3)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (2 : Fin 6) = 3 := h4.symm.trans H
        exact False.elim ((by decide : (2 : Fin 6) ≠ 3) E)
      · have h5 : f 5 = 3 := by
          have H := (hf.1 (3 : Fin 6)).1
          rwa [h3] at H
        have E : f = ![1, 0, 4, 5, 2, 3] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h4 | exact h3 | exact h5
        rw [E]
        simp [candidates]
    · have h5 : f 5 = 2 := by
        have H := (hf.1 (2 : Fin 6)).1
        rwa [h2] at H
      generalize h3 : f 3 = a
      fin_cases a
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (1 : Fin 6) = 3 := h0.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 3) E)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (0 : Fin 6) = 3 := h1.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 3) E)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (5 : Fin 6) = 3 := h2.symm.trans H
        exact False.elim ((by decide : (5 : Fin 6) ≠ 3) E)
      · exact False.elim ((hf.1 3).2 h3)
      · have h4 : f 4 = 3 := by
          have H := (hf.1 (3 : Fin 6)).1
          rwa [h3] at H
        have E : f = ![1, 0, 5, 4, 3, 2] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h5 | exact h3 | exact h4
        rw [E]
        simp [candidates]
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (2 : Fin 6) = 3 := h5.symm.trans H
        exact False.elim ((by decide : (2 : Fin 6) ≠ 3) E)
  · have h2 : f 2 = 0 := by
      have H := (hf.1 (0 : Fin 6)).1
      rwa [h0] at H
    generalize h1 : f 1 = a
    fin_cases a
    · have H := (hf.1 (1 : Fin 6)).1
      rw [h1] at H
      have E : (2 : Fin 6) = 1 := h0.symm.trans H
      exact False.elim ((by decide : (2 : Fin 6) ≠ 1) E)
    · exact False.elim ((hf.1 1).2 h1)
    · have H := (hf.1 (1 : Fin 6)).1
      rw [h1] at H
      have E : (0 : Fin 6) = 1 := h2.symm.trans H
      exact False.elim ((by decide : (0 : Fin 6) ≠ 1) E)
    · have h3 : f 3 = 1 := by
        have H := (hf.1 (1 : Fin 6)).1
        rwa [h1] at H
      generalize h4 : f 4 = a
      fin_cases a
      · have H := (hf.1 (4 : Fin 6)).1
        rw [h4] at H
        have E : (2 : Fin 6) = 4 := h0.symm.trans H
        exact False.elim ((by decide : (2 : Fin 6) ≠ 4) E)
      · have H := (hf.1 (4 : Fin 6)).1
        rw [h4] at H
        have E : (3 : Fin 6) = 4 := h1.symm.trans H
        exact False.elim ((by decide : (3 : Fin 6) ≠ 4) E)
      · have H := (hf.1 (4 : Fin 6)).1
        rw [h4] at H
        have E : (0 : Fin 6) = 4 := h2.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 4) E)
      · have H := (hf.1 (4 : Fin 6)).1
        rw [h4] at H
        have E : (1 : Fin 6) = 4 := h3.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 4) E)
      · exact False.elim ((hf.1 4).2 h4)
      · have h5 : f 5 = 4 := by
          have H := (hf.1 (4 : Fin 6)).1
          rwa [h4] at H
        have E : f = ![2, 3, 0, 1, 5, 4] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h2 | exact h1 | exact h3 | exact h4 | exact h5
        rw [E]
        simp [candidates]
    · have h4 : f 4 = 1 := by
        have H := (hf.1 (1 : Fin 6)).1
        rwa [h1] at H
      generalize h3 : f 3 = a
      fin_cases a
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (2 : Fin 6) = 3 := h0.symm.trans H
        exact False.elim ((by decide : (2 : Fin 6) ≠ 3) E)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (4 : Fin 6) = 3 := h1.symm.trans H
        exact False.elim ((by decide : (4 : Fin 6) ≠ 3) E)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (0 : Fin 6) = 3 := h2.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 3) E)
      · exact False.elim ((hf.1 3).2 h3)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (1 : Fin 6) = 3 := h4.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 3) E)
      · have h5 : f 5 = 3 := by
          have H := (hf.1 (3 : Fin 6)).1
          rwa [h3] at H
        have E : f = ![2, 4, 0, 5, 1, 3] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h2 | exact h1 | exact h4 | exact h3 | exact h5
        rw [E]
        simp [candidates]
    · have h5 : f 5 = 1 := by
        have H := (hf.1 (1 : Fin 6)).1
        rwa [h1] at H
      generalize h3 : f 3 = a
      fin_cases a
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (2 : Fin 6) = 3 := h0.symm.trans H
        exact False.elim ((by decide : (2 : Fin 6) ≠ 3) E)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (5 : Fin 6) = 3 := h1.symm.trans H
        exact False.elim ((by decide : (5 : Fin 6) ≠ 3) E)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (0 : Fin 6) = 3 := h2.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 3) E)
      · exact False.elim ((hf.1 3).2 h3)
      · have h4 : f 4 = 3 := by
          have H := (hf.1 (3 : Fin 6)).1
          rwa [h3] at H
        have E : f = ![2, 5, 0, 4, 3, 1] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h2 | exact h1 | exact h5 | exact h3 | exact h4
        rw [E]
        simp [candidates]
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (1 : Fin 6) = 3 := h5.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 3) E)
  · have h3 : f 3 = 0 := by
      have H := (hf.1 (0 : Fin 6)).1
      rwa [h0] at H
    generalize h1 : f 1 = a
    fin_cases a
    · have H := (hf.1 (1 : Fin 6)).1
      rw [h1] at H
      have E : (3 : Fin 6) = 1 := h0.symm.trans H
      exact False.elim ((by decide : (3 : Fin 6) ≠ 1) E)
    · exact False.elim ((hf.1 1).2 h1)
    · have h2 : f 2 = 1 := by
        have H := (hf.1 (1 : Fin 6)).1
        rwa [h1] at H
      generalize h4 : f 4 = a
      fin_cases a
      · have H := (hf.1 (4 : Fin 6)).1
        rw [h4] at H
        have E : (3 : Fin 6) = 4 := h0.symm.trans H
        exact False.elim ((by decide : (3 : Fin 6) ≠ 4) E)
      · have H := (hf.1 (4 : Fin 6)).1
        rw [h4] at H
        have E : (2 : Fin 6) = 4 := h1.symm.trans H
        exact False.elim ((by decide : (2 : Fin 6) ≠ 4) E)
      · have H := (hf.1 (4 : Fin 6)).1
        rw [h4] at H
        have E : (1 : Fin 6) = 4 := h2.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 4) E)
      · have H := (hf.1 (4 : Fin 6)).1
        rw [h4] at H
        have E : (0 : Fin 6) = 4 := h3.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 4) E)
      · exact False.elim ((hf.1 4).2 h4)
      · have h5 : f 5 = 4 := by
          have H := (hf.1 (4 : Fin 6)).1
          rwa [h4] at H
        have E : f = ![3, 2, 1, 0, 5, 4] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h3 | exact h1 | exact h2 | exact h4 | exact h5
        rw [E]
        simp [candidates]
    · have H := (hf.1 (1 : Fin 6)).1
      rw [h1] at H
      have E : (0 : Fin 6) = 1 := h3.symm.trans H
      exact False.elim ((by decide : (0 : Fin 6) ≠ 1) E)
    · have h4 : f 4 = 1 := by
        have H := (hf.1 (1 : Fin 6)).1
        rwa [h1] at H
      generalize h2 : f 2 = a
      fin_cases a
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (3 : Fin 6) = 2 := h0.symm.trans H
        exact False.elim ((by decide : (3 : Fin 6) ≠ 2) E)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (4 : Fin 6) = 2 := h1.symm.trans H
        exact False.elim ((by decide : (4 : Fin 6) ≠ 2) E)
      · exact False.elim ((hf.1 2).2 h2)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (0 : Fin 6) = 2 := h3.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 2) E)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (1 : Fin 6) = 2 := h4.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 2) E)
      · have h5 : f 5 = 2 := by
          have H := (hf.1 (2 : Fin 6)).1
          rwa [h2] at H
        have E : f = ![3, 4, 5, 0, 1, 2] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h3 | exact h1 | exact h4 | exact h2 | exact h5
        rw [E]
        simp [candidates]
    · have h5 : f 5 = 1 := by
        have H := (hf.1 (1 : Fin 6)).1
        rwa [h1] at H
      generalize h2 : f 2 = a
      fin_cases a
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (3 : Fin 6) = 2 := h0.symm.trans H
        exact False.elim ((by decide : (3 : Fin 6) ≠ 2) E)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (5 : Fin 6) = 2 := h1.symm.trans H
        exact False.elim ((by decide : (5 : Fin 6) ≠ 2) E)
      · exact False.elim ((hf.1 2).2 h2)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (0 : Fin 6) = 2 := h3.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 2) E)
      · have h4 : f 4 = 2 := by
          have H := (hf.1 (2 : Fin 6)).1
          rwa [h2] at H
        have E : f = ![3, 5, 4, 0, 2, 1] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h3 | exact h1 | exact h5 | exact h2 | exact h4
        rw [E]
        simp [candidates]
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (1 : Fin 6) = 2 := h5.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 2) E)
  · have h4 : f 4 = 0 := by
      have H := (hf.1 (0 : Fin 6)).1
      rwa [h0] at H
    generalize h1 : f 1 = a
    fin_cases a
    · have H := (hf.1 (1 : Fin 6)).1
      rw [h1] at H
      have E : (4 : Fin 6) = 1 := h0.symm.trans H
      exact False.elim ((by decide : (4 : Fin 6) ≠ 1) E)
    · exact False.elim ((hf.1 1).2 h1)
    · have h2 : f 2 = 1 := by
        have H := (hf.1 (1 : Fin 6)).1
        rwa [h1] at H
      generalize h3 : f 3 = a
      fin_cases a
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (4 : Fin 6) = 3 := h0.symm.trans H
        exact False.elim ((by decide : (4 : Fin 6) ≠ 3) E)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (2 : Fin 6) = 3 := h1.symm.trans H
        exact False.elim ((by decide : (2 : Fin 6) ≠ 3) E)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (1 : Fin 6) = 3 := h2.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 3) E)
      · exact False.elim ((hf.1 3).2 h3)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (0 : Fin 6) = 3 := h4.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 3) E)
      · have h5 : f 5 = 3 := by
          have H := (hf.1 (3 : Fin 6)).1
          rwa [h3] at H
        have E : f = ![4, 2, 1, 5, 0, 3] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h4 | exact h1 | exact h2 | exact h3 | exact h5
        rw [E]
        simp [candidates]
    · have h3 : f 3 = 1 := by
        have H := (hf.1 (1 : Fin 6)).1
        rwa [h1] at H
      generalize h2 : f 2 = a
      fin_cases a
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (4 : Fin 6) = 2 := h0.symm.trans H
        exact False.elim ((by decide : (4 : Fin 6) ≠ 2) E)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (3 : Fin 6) = 2 := h1.symm.trans H
        exact False.elim ((by decide : (3 : Fin 6) ≠ 2) E)
      · exact False.elim ((hf.1 2).2 h2)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (1 : Fin 6) = 2 := h3.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 2) E)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (0 : Fin 6) = 2 := h4.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 2) E)
      · have h5 : f 5 = 2 := by
          have H := (hf.1 (2 : Fin 6)).1
          rwa [h2] at H
        have E : f = ![4, 3, 5, 1, 0, 2] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h4 | exact h1 | exact h3 | exact h2 | exact h5
        rw [E]
        simp [candidates]
    · have H := (hf.1 (1 : Fin 6)).1
      rw [h1] at H
      have E : (0 : Fin 6) = 1 := h4.symm.trans H
      exact False.elim ((by decide : (0 : Fin 6) ≠ 1) E)
    · have h5 : f 5 = 1 := by
        have H := (hf.1 (1 : Fin 6)).1
        rwa [h1] at H
      generalize h2 : f 2 = a
      fin_cases a
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (4 : Fin 6) = 2 := h0.symm.trans H
        exact False.elim ((by decide : (4 : Fin 6) ≠ 2) E)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (5 : Fin 6) = 2 := h1.symm.trans H
        exact False.elim ((by decide : (5 : Fin 6) ≠ 2) E)
      · exact False.elim ((hf.1 2).2 h2)
      · have h3 : f 3 = 2 := by
          have H := (hf.1 (2 : Fin 6)).1
          rwa [h2] at H
        have E : f = ![4, 5, 3, 2, 0, 1] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h4 | exact h1 | exact h5 | exact h2 | exact h3
        rw [E]
        simp [candidates]
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (0 : Fin 6) = 2 := h4.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 2) E)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (1 : Fin 6) = 2 := h5.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 2) E)
  · have h5 : f 5 = 0 := by
      have H := (hf.1 (0 : Fin 6)).1
      rwa [h0] at H
    generalize h1 : f 1 = a
    fin_cases a
    · have H := (hf.1 (1 : Fin 6)).1
      rw [h1] at H
      have E : (5 : Fin 6) = 1 := h0.symm.trans H
      exact False.elim ((by decide : (5 : Fin 6) ≠ 1) E)
    · exact False.elim ((hf.1 1).2 h1)
    · have h2 : f 2 = 1 := by
        have H := (hf.1 (1 : Fin 6)).1
        rwa [h1] at H
      generalize h3 : f 3 = a
      fin_cases a
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (5 : Fin 6) = 3 := h0.symm.trans H
        exact False.elim ((by decide : (5 : Fin 6) ≠ 3) E)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (2 : Fin 6) = 3 := h1.symm.trans H
        exact False.elim ((by decide : (2 : Fin 6) ≠ 3) E)
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (1 : Fin 6) = 3 := h2.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 3) E)
      · exact False.elim ((hf.1 3).2 h3)
      · have h4 : f 4 = 3 := by
          have H := (hf.1 (3 : Fin 6)).1
          rwa [h3] at H
        have E : f = ![5, 2, 1, 4, 3, 0] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h5 | exact h1 | exact h2 | exact h3 | exact h4
        rw [E]
        simp [candidates]
      · have H := (hf.1 (3 : Fin 6)).1
        rw [h3] at H
        have E : (0 : Fin 6) = 3 := h5.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 3) E)
    · have h3 : f 3 = 1 := by
        have H := (hf.1 (1 : Fin 6)).1
        rwa [h1] at H
      generalize h2 : f 2 = a
      fin_cases a
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (5 : Fin 6) = 2 := h0.symm.trans H
        exact False.elim ((by decide : (5 : Fin 6) ≠ 2) E)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (3 : Fin 6) = 2 := h1.symm.trans H
        exact False.elim ((by decide : (3 : Fin 6) ≠ 2) E)
      · exact False.elim ((hf.1 2).2 h2)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (1 : Fin 6) = 2 := h3.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 2) E)
      · have h4 : f 4 = 2 := by
          have H := (hf.1 (2 : Fin 6)).1
          rwa [h2] at H
        have E : f = ![5, 3, 4, 1, 2, 0] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h5 | exact h1 | exact h3 | exact h2 | exact h4
        rw [E]
        simp [candidates]
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (0 : Fin 6) = 2 := h5.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 2) E)
    · have h4 : f 4 = 1 := by
        have H := (hf.1 (1 : Fin 6)).1
        rwa [h1] at H
      generalize h2 : f 2 = a
      fin_cases a
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (5 : Fin 6) = 2 := h0.symm.trans H
        exact False.elim ((by decide : (5 : Fin 6) ≠ 2) E)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (4 : Fin 6) = 2 := h1.symm.trans H
        exact False.elim ((by decide : (4 : Fin 6) ≠ 2) E)
      · exact False.elim ((hf.1 2).2 h2)
      · have h3 : f 3 = 2 := by
          have H := (hf.1 (2 : Fin 6)).1
          rwa [h2] at H
        have E : f = ![5, 4, 3, 2, 1, 0] := by
          funext i
          fin_cases i <;> first | exact h0 | exact h5 | exact h1 | exact h4 | exact h2 | exact h3
        rw [E]
        simp [candidates]
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (1 : Fin 6) = 2 := h4.symm.trans H
        exact False.elim ((by decide : (1 : Fin 6) ≠ 2) E)
      · have H := (hf.1 (2 : Fin 6)).1
        rw [h2] at H
        have E : (0 : Fin 6) = 2 := h5.symm.trans H
        exact False.elim ((by decide : (0 : Fin 6) ≠ 2) E)
    · have H := (hf.1 (1 : Fin 6)).1
      rw [h1] at H
      have E : (0 : Fin 6) = 1 := h5.symm.trans H
      exact False.elim ((by decide : (0 : Fin 6) ≠ 1) E)

lemma count_three : count 3 = 14 := by
  rw [count_filter]
  have E : (Finset.univ.filter (Good (α := Fin 6))) = candidates.filter Good := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨candidate_complete f h, h⟩, And.right⟩
  change (Finset.univ.filter (Good (α := Fin 6))).card = 14
  rw [E]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma small_counts : count 0 = 1 ∧ count 1 = 1 ∧ count 2 = 3 ∧ count 3 = 14 := by
  refine ⟨?_, ?_, ?_, count_three⟩ <;> rw [count_filter] <;> decide
end A256330

theorem OMA.solution : type_of% @OMA.S_oeis_a256330.main := by
  obtain ⟨h0, h1, h2, h3⟩ := A256330.small_counts
  refine ⟨h0, h1, h2, h3, ?_⟩
  intro n hn
  change Nat.card (A256330.Match n) = _
  rw [← Nat.card_congr (Equiv.ofBijective A256330.forward
    ⟨A256330.forward_inj hn, A256330.forward_surj hn⟩), A256330.data_card]
