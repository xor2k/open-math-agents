import OMAStatements.S_mo_384685

namespace OMA.P_mo_384685

open OMA.S_mo_384685

open Cardinal

/-! ### Maximal antichains -/

section
variable {Q : Type} [Preorder Q]

lemma csymm {p q : Q} (h : Compat p q) : Compat q p := by obtain ⟨r, h1, h2⟩ := h; exact ⟨r, h2, h1⟩
lemma cmono {p q p' q' : Q} (h : Compat p q) (h1 : p ≤ p') (h2 : q ≤ q') : Compat p' q' := by
  obtain ⟨r, h3, h4⟩ := h; exact ⟨r, h3.trans h1, h4.trans h2⟩

lemma max_anti (x : Q) (S : Set Q) (hS : ∀ y ≤ x, ∃ z ∈ S, z ≤ y) :
    ∃ A : Set Q, (∀ a ∈ A, a ∈ S ∧ a ≤ x) ∧ (∀ a ∈ A, ∀ b ∈ A, Compat a b → a = b) ∧ ∀ y ≤ x, ∃ a ∈ A, Compat a y := by
  obtain ⟨A, hA⟩ := zorn_subset {A : Set Q | (∀ a ∈ A, a ∈ S ∧ a ≤ x) ∧ ∀ a ∈ A, ∀ b ∈ A, Compat a b → a = b} (by
    intro c hc hc'
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro a ⟨s, hs, ha⟩; exact (hc hs).1 a ha
    · rintro a ⟨s, hs, ha⟩ b ⟨t, ht, hb⟩ h
      rcases hc'.total hs ht with h1 | h1
      · exact (hc ht).2 a (h1 ha) b hb h
      · exact (hc hs).2 a ha b (h1 hb) h)
  refine ⟨A, hA.prop.1, hA.prop.2, fun y hy => ?_⟩
  obtain ⟨z, hz, hzy⟩ := hS y hy
  by_contra hn
  push Not at hn
  have h1 : ∀ a ∈ A, ¬ Compat a z := fun a ha h => hn a ha (cmono h le_rfl hzy)
  have h2 : insert z A ⊆ A := hA.le_of_ge ⟨?_, ?_⟩ (Set.subset_insert z A)
  · exact h1 z (h2 (Set.mem_insert z A)) ⟨z, le_rfl, le_rfl⟩
  · rintro a (rfl | ha)
    · exact ⟨hz, hzy.trans hy⟩
    · exact hA.prop.1 a ha
  · rintro a (rfl | ha) b (rfl | hb) h
    · rfl
    · exact absurd (csymm h) (h1 b hb)
    · exact absurd h (h1 a ha)
    · exact hA.prop.2 a ha b hb h
end

/-! ### Finite partial functions from omega to L -/

structure C (L : Type) : Type where
  val : ℕ → Option L
  fin : {n | val n ≠ none}.Finite

instance (L : Type) : Preorder (C L) where
  le q p := ∀ n a, p.val n = some a → q.val n = some a
  le_refl _ _ _ h := h
  le_trans _ _ _ h h' n a e := h n a (h' n a e)

variable {L : Type}

def C.emp : C L := ⟨fun _ => none, by simp⟩
lemma C.le_emp (s : C L) : s ≤ C.emp := fun n a h => by simp [C.emp] at h
def C.upd (s : C L) (n : ℕ) (a : L) : C L :=
  ⟨fun m => if m = n then some a else s.val m, (s.fin.insert n).subset fun m hm => by
    by_cases h : m = n
    · exact Or.inl h
    · right; simpa [h] using hm⟩
lemma C.upd_le (s : C L) (n : ℕ) (a : L) (h : s.val n = none) : s.upd n a ≤ s := fun m b hb => by
  have : m ≠ n := by rintro rfl; rw [h] at hb; cases hb
  simp [C.upd, this, hb]
lemma C.upd_val (s : C L) (n : ℕ) (a : L) : (s.upd n a).val n = some a := by simp [C.upd]
lemma C.free (s : C L) : ∃ n, s.val n = none := by
  obtain ⟨n, hn⟩ := s.fin.exists_notMem
  exact ⟨n, by simpa using hn⟩

lemma C.card [Infinite L] : #(C L) ≤ #L := by
  classical
  let f : C L → Finset (ℕ × L) := fun s => (s.fin.toFinset.biUnion fun n => (s.val n).elim ∅ fun a => {(n, a)})
  have hf : ∀ s n a, (n, a) ∈ f s ↔ s.val n = some a := by
    intro s n a
    simp only [f, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, hm, h⟩
      cases e : s.val m with
      | none => exact absurd e hm
      | some b => rw [e] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact e
    · intro h; exact ⟨n, by simp [h], by simp [h]⟩
  have hi : Function.Injective f := by
    intro s t h
    have : s.val = t.val := by
      funext n
      ext a
      rw [← hf, ← hf, h]
    cases s; cases t; cases this; rfl
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_finset_of_infinite, mk_prod]
  simp only [lift_id, mk_nat]
  exact (mul_le_max_of_aleph0_le_left le_rfl).trans (max_le (aleph0_le_mk L) le_rfl)

/-! ### The tree of finite sequences is dense in P × Col(ω, L) -/

/-- Finite sequences; the longer ones, extended at the head, are stronger. -/
structure Tr (L : Type) : Type where
  l : List L

instance (L : Type) : Preorder (Tr L) where
  le q p := p.l <:+ q.l
  le_refl _ := List.suffix_refl _
  le_trans _ _ _ h h' := List.IsSuffix.trans h' h

section
variable {P : Type} [Preorder P] [OrderTop P]

omit [OrderTop P] in
lemma compat_val {x y : P × C L} (h : Compat x y) {n : ℕ} {a b : L} (h1 : x.2.val n = some a) (h2 : y.2.val n = some b) : a = b := by
  obtain ⟨r, h3, h4⟩ := h
  have e1 := h3.2 n a h1
  have e2 := h4.2 n b h2
  rw [e1] at e2; exact Option.some.inj e2

omit [OrderTop P] in
lemma level [Infinite L] (hP : #P ≤ #L) (q : L → P × C L) (n : ℕ) (x : P × C L) : ∃ f : L → P × C L,
    (∀ a, f a ≤ x) ∧ (∀ a b, Compat (f a) (f b) → a = b) ∧ (∀ y ≤ x, ∃ a, Compat (f a) y) ∧
      ∀ a, ∃ b, (f a).2.val n = some b ∧ (f a ≤ q b ∨ ¬ Compat (f a) (q b)) := by
  let S : Set (P × C L) := {z | ∃ b, z.2.val n = some b ∧ (z ≤ q b ∨ ¬ Compat z (q b))}
  have hS : ∀ y, ∃ z ∈ S, z ≤ y := by
    intro y
    obtain ⟨z, b, h1, h2⟩ : ∃ z b, z ≤ y ∧ z.2.val n = some b := by
      cases e : y.2.val n with
      | none =>
        obtain ⟨b⟩ : Nonempty L := inferInstance
        exact ⟨(y.1, y.2.upd n b), b, ⟨le_rfl, C.upd_le _ _ _ e⟩, C.upd_val _ _ _⟩
      | some b => exact ⟨y, b, le_rfl, e⟩
    by_cases h3 : Compat z (q b)
    · obtain ⟨r, h4, h5⟩ := h3
      exact ⟨r, ⟨b, h4.2 n b h2, Or.inl h5⟩, h4.trans h1⟩
    · exact ⟨z, ⟨b, h2, Or.inr h3⟩, h1⟩
  obtain ⟨m, hm⟩ := x.2.free
  let t : L → P × C L := fun a => (x.1, x.2.upd m a)
  have ht : ∀ a, t a ≤ x := fun a => ⟨le_rfl, C.upd_le _ _ _ hm⟩
  have h := fun a => max_anti (t a) S fun y _ => hS y
  choose A h1 h2 h3 using h
  let B : Set (P × C L) := ⋃ a, A a
  have hAn : ∀ a, ∃ z, z ∈ A a := fun a => by obtain ⟨z, hz, -⟩ := h3 a _ le_rfl; exact ⟨z, hz⟩
  have hdis : ∀ a b y z, y ∈ A a → z ∈ A b → Compat y z → a = b := fun a b y z hy hz hc =>
    compat_val (cmono hc (h1 a y hy).2 (h1 b z hz).2) (C.upd_val _ _ _) (C.upd_val _ _ _)
  have hB : #B = #L := by
    apply le_antisymm
    · refine (mk_set_le B).trans ?_
      rw [mk_prod]
      simp only [lift_id]
      exact (mul_le_mul' hP C.card).trans (mul_eq_self (aleph0_le_mk L)).le
    · choose g hg using hAn
      refine mk_le_of_injective (f := fun a => (⟨g a, Set.mem_iUnion.2 ⟨a, hg a⟩⟩ : B)) fun a b e => ?_
      have e' : g a = g b := congrArg Subtype.val e
      exact hdis a b _ _ (hg a) (hg b) ⟨g a, le_rfl, e'.le⟩
  obtain ⟨f⟩ := Cardinal.eq.1 hB.symm
  refine ⟨fun a => (f a).1, fun a => ?_, fun a b hc => ?_, fun y hy => ?_, fun a => ?_⟩
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.1 (f a).2
    exact (h1 c _ hc).2.trans (ht c)
  · obtain ⟨c, hc'⟩ := Set.mem_iUnion.1 (f a).2
    obtain ⟨d, hd⟩ := Set.mem_iUnion.1 (f b).2
    have := hdis c d _ _ hc' hd hc
    subst this
    exact f.injective (Subtype.ext (h2 c _ hc' _ hd hc))
  · obtain ⟨z, c, hz, hzc⟩ : ∃ z c, z ≤ y ∧ z ≤ t c := by
      cases e : y.2.val m with
      | none =>
        obtain ⟨b⟩ : Nonempty L := inferInstance
        refine ⟨(y.1, y.2.upd m b), b, ⟨le_rfl, C.upd_le _ _ _ e⟩, hy.1, fun k d hd => ?_⟩
        by_cases hk : k = m
        · subst hk; rw [C.upd_val] at hd ⊢; exact hd
        · simp only [t, C.upd, if_neg hk] at hd ⊢; exact hy.2 k d hd
      | some b =>
        refine ⟨y, b, le_rfl, hy.1, fun k d hd => ?_⟩
        by_cases hk : k = m
        · subst hk; rw [C.upd_val] at hd; rw [e]; exact hd
        · simp only [t, C.upd, if_neg hk] at hd; exact hy.2 k d hd
    obtain ⟨a, ha, hc⟩ := h3 c z hzc
    refine ⟨f.symm ⟨a, Set.mem_iUnion.2 ⟨c, ha⟩⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact cmono hc le_rfl hz
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.1 (f a).2
    exact (h1 c _ hc).1

theorem tree [Infinite L] (hP : #P ≤ #L) : ∃ e : Tr L → P × C L, DenseEmb e := by
  have h1 : #(P × C L) ≤ #L := by
    rw [mk_prod]; simp only [lift_id]
    exact (mul_le_mul' hP C.card).trans (mul_eq_self (aleph0_le_mk L)).le
  obtain ⟨q, hq⟩ : ∃ q : L → P × C L, Function.Surjective q := by
    obtain ⟨i⟩ := h1
    have : Nonempty (P × C L) := ⟨(⊤, C.emp)⟩
    exact ⟨Function.invFun i, Function.invFun_surjective i.injective⟩
  choose f f1 f2 f3 f4 using fun n x => level (P := P) hP q n x
  let e : List L → P × C L := fun l => l.rec (⊤, C.emp) fun a l x => f l.length x a
  have e1 : ∀ a l, e (a :: l) = f l.length (e l) a := fun _ _ => rfl
  have mono : ∀ l l', l <:+ l' → e l' ≤ e l := by
    rintro l _ ⟨m, rfl⟩
    induction m with
    | nil => exact le_rfl
    | cons a m ih => exact (f1 _ _ a).trans ih
  have inj : ∀ l l', l.length = l'.length → Compat (e l) (e l') → l = l' := by
    intro l
    induction l with
    | nil => intro l' h _; exact (List.length_eq_zero_iff.1 h.symm).symm
    | cons a l ih =>
      intro l' h hc
      cases l' with
      | nil => simp at h
      | cons b l' =>
        have h' : l.length = l'.length := by simpa using h
        have := ih l' h' (cmono hc (f1 _ _ a) (f1 _ _ b))
        subst this
        rw [f2 _ _ a b hc]
  have max : ∀ n r, ∃ l, l.length = n ∧ Compat (e l) r := by
    intro n
    induction n with
    | zero => exact fun r => ⟨[], rfl, r, ⟨le_top, C.le_emp _⟩, le_rfl⟩
    | succ n ih =>
      intro r
      obtain ⟨l, rfl, u, h2, h3⟩ := ih r
      obtain ⟨a, ha⟩ := f3 l.length (e l) u h2
      exact ⟨a :: l, rfl, cmono ha le_rfl h3⟩
  have half : ∀ l l', l.length ≤ l'.length → Compat (e l) (e l') → l <:+ l' := by
    intro l l' h hc
    have h2 : l'.drop (l'.length - l.length) <:+ l' := List.drop_suffix _ _
    have h3 := inj l _ (by rw [List.length_drop]; omega) (cmono hc le_rfl (mono _ _ h2))
    rw [h3]; exact h2
  refine ⟨fun t => e t.l, fun c d h => mono _ _ h, fun c d h => ?_, fun p => ?_⟩
  · rcases le_total c.l.length d.l.length with h2 | h2
    · exact ⟨d, half _ _ h2 h, le_rfl⟩
    · exact ⟨c, le_rfl, half _ _ h2 (csymm h)⟩
  · obtain ⟨n, hn⟩ := p.2.free
    obtain ⟨a, ha⟩ := hq p
    let r : P × C L := (p.1, p.2.upd n a)
    have hr : r ≤ p := ⟨le_rfl, C.upd_le _ _ _ hn⟩
    obtain ⟨l, hl, hc⟩ := max (n + 1) r
    cases l with
    | nil => simp at hl
    | cons b l =>
      have hl' : l.length = n := by simpa using hl
      subst hl'
      obtain ⟨c, h3, h4⟩ := f4 l.length (e l) b
      have h5 : c = a := compat_val hc h3 (C.upd_val _ _ _)
      subst h5
      rw [ha] at h4
      exact ⟨⟨b :: l⟩, h4.resolve_right (not_not.2 (cmono hc le_rfl hr))⟩
end

open Cardinal

/-! ### Splitting the collapse at one coordinate -/

variable {κ : Cardinal.{0}} (l : Ordinal.{0})

/-- The conditions which are empty at the coordinate l. -/
structure Rest (κ : Cardinal.{0}) (l : Ordinal.{0}) : Type 1 where
  p : Levy κ
  none : ∀ n, p.val (l, n) = none

instance (κ : Cardinal.{0}) (l : Ordinal.{0}) : Preorder (Rest κ l) where
  le q p := q.p ≤ p.p
  le_refl _ := le_refl _
  le_trans _ _ _ h h' := le_trans h h'

variable {l} {L : Type} (i : L ≃ {β : Ordinal.{0} // β < l}) (hl : l < κ.ord)

noncomputable def glue (s : C L) (r : Rest κ l) : Levy κ where
  val x := by classical exact if x.1 = l then (s.val x.2).map fun a => (i a).1 else r.p.val x
  fin := by
    refine ((s.fin.image fun n => (l, n)).union r.p.fin).subset fun x hx => ?_
    by_cases h : x.1 = l
    · left
      refine ⟨x.2, fun h2 => hx ?_, by rw [← h]⟩
      simp [h, h2]
    · right; simpa [h] using hx
  bound x β h := by
    by_cases hx : x.1 = l
    · simp only [hx, if_true] at h
      obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [hx]; exact ⟨hl, (i a).2⟩
    · simp only [hx, if_false] at h; exact r.p.bound x β h

noncomputable def rst (c : Levy κ) : Rest κ l where
  p := { val := fun x => by classical exact if x.1 = l then none else c.val x
         fin := c.fin.subset fun x hx => by
          by_cases h : x.1 = l
          · simp [h] at hx
          · simpa [h] using hx
         bound := fun x β h => by
          by_cases hx : x.1 = l
          · simp [hx] at h
          · simp only [hx, if_false] at h; exact c.bound x β h }
  none n := by simp

def col (c : Levy κ) : C L where
  val n := match h : c.val (l, n) with
    | none => none
    | some β => some (i.symm ⟨β, (c.bound _ _ h).2⟩)
  fin := by
    refine (c.fin.image Prod.snd).subset fun n hn => ⟨(l, n), fun h => hn ?_, rfl⟩
    split
    · rfl
    · rename_i h'; rw [h] at h'; cases h'

lemma col_val {c : Levy κ} {n : ℕ} {a : L} : (col i c).val n = some a ↔ c.val (l, n) = some (i a).1 := by
  simp only [col]
  split
  · rename_i h; simp [h]
  · rename_i β h
    rw [Option.some.injEq, Equiv.symm_apply_eq]
    exact ⟨fun h2 => h.trans (congrArg some (congrArg Subtype.val h2)), fun h2 => Subtype.ext (Option.some.inj (h.symm.trans h2))⟩

lemma glue_l (s : C L) (r : Rest κ l) (n : ℕ) : (glue i hl s r).val (l, n) = (s.val n).map fun a => (i a).1 := by simp [glue]
lemma glue_ne (s : C L) (r : Rest κ l) {x : Ordinal.{0} × ℕ} (h : x.1 ≠ l) : (glue i hl s r).val x = r.p.val x := by simp [glue, h]

lemma le_glue {c : Levy κ} {s : C L} {r : Rest κ l} : c ≤ glue i hl s r ↔ col i c ≤ s ∧ rst c ≤ r := by
  constructor
  · intro h
    refine ⟨fun n a ha => (col_val i).2 (h _ _ (by rw [glue_l, ha]; rfl)), fun x β hx => ?_⟩
    have h1 : x.1 ≠ l := by
      intro e
      have := r.none x.2
      rw [show (l, x.2) = x from Prod.ext e.symm rfl, hx] at this
      cases this
    have h2 := h x β (by rw [glue_ne i hl s r h1]; exact hx)
    simp only [rst, if_neg h1]; exact h2
  · rintro ⟨h1, h2⟩ ⟨α, n⟩ β hx
    by_cases e : α = l
    · subst e
      rw [glue_l] at hx
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact (col_val i).1 (h1 n a ha)
    · rw [glue_ne i hl s r e] at hx
      have := h2 _ _ hx
      simpa only [rst, if_neg e] using this
lemma glue_le {c : Levy κ} {s : C L} {r : Rest κ l} (h1 : s ≤ col i c) (h2 : r ≤ rst c) : glue i hl s r ≤ c := by
  rintro ⟨α, n⟩ β hx
  by_cases e : α = l
  · subst e
    rw [glue_l]
    have h3 := (c.bound _ _ hx).2
    rw [h1 n (i.symm ⟨β, h3⟩) ((col_val i).2 (by simpa using hx))]
    simp
  · rw [glue_ne i hl s r e]
    exact h2 _ _ (by simpa only [rst, if_neg e] using hx)
lemma glue_mono {s s' : C L} {r r' : Rest κ l} (h1 : s ≤ s') (h2 : r ≤ r') : glue i hl s r ≤ glue i hl s' r' := by
  rintro ⟨α, n⟩ β hx
  by_cases e : α = l
  · subst e
    rw [glue_l] at hx ⊢
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hx
    rw [h1 n a ha]; rfl
  · rw [glue_ne i hl _ _ e] at hx ⊢
    exact h2 _ _ hx

lemma emb {P : Type} [Preorder P] {e : Tr L → P × C L} (he : DenseEmb e) :
    DenseEmb fun x : Tr L × Rest κ l => ((e x.1).1, glue i hl (e x.1).2 x.2) := by
  refine ⟨fun c d h => ?_, fun c d h => ?_, fun p => ?_⟩
  · have h1 := he.mono _ _ h.1
    exact ⟨h1.1, glue_mono i hl h1.2 h.2⟩
  · obtain ⟨r, h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := (le_glue i hl).1 h1.2
    obtain ⟨h5, h6⟩ := (le_glue i hl).1 h2.2
    obtain ⟨t, h7, h8⟩ := he.compat c.1 d.1 ⟨(r.1, col i r.2), ⟨h1.1, h3⟩, ⟨h2.1, h5⟩⟩
    exact ⟨(t, rst r.2), ⟨h7, h4⟩, ⟨h8, h6⟩⟩
  · obtain ⟨t, ht⟩ := he.dense (p.1, col i p.2)
    exact ⟨(t, rst p.2), ht.1, glue_le i hl ht.2 le_rfl⟩

lemma emb_unit {e : Tr L → Unit × C L} (he : DenseEmb e) :
    DenseEmb fun x : Tr L × Rest κ l => glue i hl (e x.1).2 x.2 := by
  have h := emb i hl he
  refine ⟨fun c d h1 => (h.mono c d h1).2, fun c d h1 => h.compat c d ?_, fun p => ?_⟩
  · obtain ⟨r, h2, h3⟩ := h1
    exact ⟨((), r), ⟨le_rfl, h2⟩, ⟨le_rfl, h3⟩⟩
  · obtain ⟨d, hd⟩ := h.dense ((), p)
    exact ⟨d, hd.2⟩

/-! ### Homogeneity -/

def perm (κ : Cardinal.{0}) (σ : Equiv.Perm ℕ) (p : Levy κ) : Levy κ where
  val x := p.val (x.1, σ x.2)
  fin := by
    refine (p.fin.image fun x => (x.1, σ.symm x.2)).subset fun x hx => ⟨(x.1, σ x.2), hx, by simp⟩
  bound x β h := p.bound (x.1, σ x.2) β h

lemma levy_ext {p q : Levy κ} (h : p.val = q.val) : p = q := by
  cases p; cases q; cases h; rfl

def permIso (κ : Cardinal.{0}) (σ : Equiv.Perm ℕ) : Levy κ ≃o Levy κ where
  toFun := perm κ σ
  invFun := perm κ σ.symm
  left_inv p := levy_ext (by funext x; simp [perm])
  right_inv p := levy_ext (by funext x; simp [perm])
  map_rel_iff' := by
    intro p q
    constructor
    · intro h x β hx
      have := h (x.1, σ.symm x.2) β (by simpa [perm] using hx)
      simpa [perm] using this
    · intro h x β hx; exact h _ β hx

def swp (M n : ℕ) : ℕ := if n < M then n + M else if n < 2 * M then n - M else n
lemma swp_swp (M n : ℕ) : swp M (swp M n) = n := by
  unfold swp; split_ifs <;> omega

lemma homog (p q : Levy κ) : ∃ π : Levy κ ≃o Levy κ, Compat (π p) q := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, (p.val x ≠ none ∨ q.val x ≠ none) → x.2 < M := by
    obtain ⟨M, hM⟩ := ((p.fin.union q.fin).image Prod.snd).bddAbove
    exact ⟨M + 1, fun x hx => Nat.lt_succ_of_le (hM ⟨x, hx, rfl⟩)⟩
  let σ : Equiv.Perm ℕ := ⟨swp M, swp M, swp_swp M, swp_swp M⟩
  have hd : ∀ x, q.val x ≠ none → (perm κ σ p).val x = none := by
    intro x hx
    by_contra h
    have h1 := hM x (Or.inr hx)
    have h2 := hM (x.1, σ x.2) (Or.inl h)
    simp only [σ, Equiv.coe_fn_mk, swp, if_pos h1] at h2
    omega
  refine ⟨permIso κ σ, ⟨fun x => if q.val x = none then (perm κ σ p).val x else q.val x, ?_, ?_⟩, ?_, ?_⟩
  · refine ((perm κ σ p).fin.union q.fin).subset fun x hx => ?_
    by_cases h : q.val x = none
    · left; simpa [h] using hx
    · right; exact h
  · intro x β hx
    by_cases h : q.val x = none
    · simp only [h, if_true] at hx; exact (perm κ σ p).bound x β hx
    · simp only [h, if_false] at hx; exact q.bound x β hx
  · intro x β hx
    have hx' : (perm κ σ p).val x = some β := hx
    have h : q.val x = none := by
      by_contra h; rw [hd x h] at hx'; cases hx'
    simp only [h, if_true]; exact hx'
  · intro x β hx
    simp [hx]

theorem main : ∀ κ : Cardinal.{0}, ℵ₀ < κ →
    (∀ (P : Type) [Preorder P] [OrderTop P], #P < κ → ForcingEquiv (P × Levy κ) (Levy κ)) ∧
    ∀ p q : Levy κ, ∃ π : Levy κ ≃o Levy κ, Compat (π p) q := by
  intro κ hκ
  refine ⟨fun P _ _ hP => ?_, homog⟩
  let lam : Cardinal.{0} := max #P ℵ₀
  have h1 : lam < κ := max_lt hP hκ
  let L : Type := lam.ord.ToType
  have hL : #L = lam := by simp [L]
  have : Infinite L := by rw [infinite_iff, hL]; exact le_max_right _ _
  have i : L ≃ {β : Ordinal.{0} // β < lam.ord} := Ordinal.ToType.mk.symm.toEquiv
  have hl : lam.ord < κ.ord := ord_lt_ord.2 h1
  obtain ⟨e, he⟩ := tree (P := P) (L := L) (by rw [hL]; exact le_max_left _ _)
  obtain ⟨e', he'⟩ := tree (P := Unit) (L := L) (by
    rw [hL, mk_unit]; exact one_le_aleph0.trans (le_max_right _ _))
  exact ⟨Tr L × Rest κ lam.ord, inferInstance, _, _, emb i hl he, emb_unit i hl he'⟩

end OMA.P_mo_384685

theorem OMA.solution : type_of% @OMA.S_mo_384685.main := by
  exact OMA.P_mo_384685.main
