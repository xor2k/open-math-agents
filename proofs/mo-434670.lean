import OMAStatements.S_mo_434670

namespace OMA.P_mo_434670

open OMA.S_mo_434670 Set

/-- x is a von Neumann ordinal. -/
def IsOrd (x : ZFSet.{0}) : Prop := ∃ a : Ordinal.{0}, x = a.toZFSet

abbrev Or : Type 1 := Ordinal.{0}

/-! ### Definability over a transitive model -/

section Def
variable {M : Set ZFSet.{0}}

/-- P is defined over M by a formula. -/
def D (M : Set ZFSet.{0}) (P : (ℕ → ZFSet.{0}) → Prop) : Prop :=
  ∃ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → (Sat M p v ↔ P v)

lemma cons_mem {x : ZFSet.{0}} {v : ℕ → ZFSet.{0}} (hx : x ∈ M) (hv : ∀ n, v n ∈ M) : ∀ n, cons x v n ∈ M
  | 0 => hx
  | n + 1 => hv n

lemma D.congr {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : ∀ v, (∀ n, v n ∈ M) → (P v ↔ Q v)) : D M Q := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v hv => (hp v hv).trans (h' v hv)⟩

lemma D.mem (i j : ℕ) : D M fun v => v i ∈ v j := ⟨.mem i j, fun _ _ => Iff.rfl⟩
lemma D.eq (i j : ℕ) : D M fun v => v i = v j := ⟨.eq i j, fun _ _ => Iff.rfl⟩

lemma D.neg {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) : D M fun v => ¬ P v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.neg p, fun v hv => not_congr (hp v hv)⟩

lemma D.and {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : D M Q) : D M fun v => P v ∧ Q v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨.and p q, fun v hv => and_congr (hp v hv) (hq v hv)⟩

lemma D.all {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) : D M fun v => ∀ x ∈ M, P (cons x v) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.all p, fun v hv => forall₂_congr fun x hx => hp _ (cons_mem hx hv)⟩

lemma D.imp {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : D M Q) : D M fun v => P v → Q v :=
  (h.and h'.neg).neg.congr fun v _ => by tauto

lemma D.or {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : D M Q) : D M fun v => P v ∨ Q v :=
  (h.neg.and h'.neg).neg.congr fun v _ => by tauto

lemma D.iff {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : D M Q) : D M fun v => (P v ↔ Q v) :=
  ((h.imp h').and (h'.imp h)).congr fun v _ => by tauto

lemma D.ex {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) : D M fun v => ∃ x ∈ M, P (cons x v) :=
  h.neg.all.neg.congr fun v _ => by push Not; rfl

/-- Renaming of variables. -/
def lift (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => s n + 1

def ren : Fm → (ℕ → ℕ) → Fm
  | .mem i j, s => .mem (s i) (s j)
  | .eq i j, s => .eq (s i) (s j)
  | .neg p, s => .neg (ren p s)
  | .and p q, s => .and (ren p s) (ren q s)
  | .all p, s => .all (ren p (lift s))

lemma sat_ren (p : Fm) : ∀ (s : ℕ → ℕ) (v : ℕ → ZFSet.{0}), Sat M (ren p s) v ↔ Sat M p fun n => v (s n) := by
  induction p with
  | mem i j => intro s v; rfl
  | eq i j => intro s v; rfl
  | neg p ih => intro s v; exact not_congr (ih s v)
  | and p q h1 h2 => intro s v; exact and_congr (h1 s v) (h2 s v)
  | all p ih =>
    intro s v
    refine forall₂_congr fun x _ => ?_
    rw [ih]
    have : (fun n => cons x v (lift s n)) = cons x fun n => v (s n) := by
      funext n; cases n <;> rfl
    rw [this]

lemma D.ren {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (s : ℕ → ℕ) : D M fun v => P fun n => v (s n) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨OMA.P_mo_434670.ren p s, fun v hv => (sat_ren p s v).trans (hp _ fun n => hv _)⟩

variable (hM : InnerZF M)
include hM

lemma sing_mem {x : ZFSet.{0}} (hx : x ∈ M) : ({x} : ZFSet.{0}) ∈ M := by
  have := hM.pair x hx x hx
  rwa [show ({x, x} : ZFSet.{0}) = {x} by ext z; simp] at this

lemma pair_mem {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : ZFSet.pair x y ∈ M :=
  hM.pair _ (sing_mem hM hx) _ (hM.pair _ hx _ hy)

lemma of_pair_mem {x y : ZFSet.{0}} (h : ZFSet.pair x y ∈ M) : x ∈ M ∧ y ∈ M := by
  have h1 : ({x, y} : ZFSet.{0}) ∈ M := hM.trans _ h _ (by simp [ZFSet.pair])
  exact ⟨hM.trans _ h1 _ (by simp), hM.trans _ h1 _ (by simp)⟩

lemma ext_mem {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : x = y ↔ ∀ z ∈ M, (z ∈ x ↔ z ∈ y) := by
  constructor
  · rintro rfl z _; rfl
  · intro h
    ext z
    exact ⟨fun hz => (h z (hM.trans _ hx _ hz)).1 hz, fun hz => (h z (hM.trans _ hy _ hz)).2 hz⟩

lemma D.pair (i j k : ℕ) : D M fun v => v k = ZFSet.pair (v i) (v j) := by
  have h1 : D M fun v => ∃ s ∈ M, ∃ t ∈ M, (∀ z ∈ M, (z ∈ s ↔ z = v i)) ∧
      (∀ z ∈ M, (z ∈ t ↔ (z = v i ∨ z = v j))) ∧ ∀ z ∈ M, (z ∈ v k ↔ (z = s ∨ z = t)) :=
    (D.ex (D.ex (((D.mem 0 2).iff (D.eq 0 (i + 3))).all.and
      (((D.mem 0 1).iff ((D.eq 0 (i + 3)).or (D.eq 0 (j + 3)))).all.and
        ((D.mem 0 (k + 3)).iff ((D.eq 0 2).or (D.eq 0 1))).all))))
  refine h1.congr fun v hv => ?_
  constructor
  · rintro ⟨s, hs, t, ht, h1, h2, h3⟩
    have e1 : s = {v i} := (ext_mem hM hs (sing_mem hM (hv i))).2 fun z hz => by simpa using h1 z hz
    have e2 : t = {v i, v j} := (ext_mem hM ht (hM.pair _ (hv i) _ (hv j))).2 fun z hz => by simpa using h2 z hz
    refine (ext_mem hM (hv k) (pair_mem hM (hv i) (hv j))).2 fun z hz => ?_
    rw [h3 z hz, e1, e2]; simp [ZFSet.pair]
  · intro h
    refine ⟨{v i}, sing_mem hM (hv i), {v i, v j}, hM.pair _ (hv i) _ (hv j), ?_, ?_, ?_⟩
    · intro z _; simp
    · intro z _; simp
    · intro z _; rw [h]; simp [ZFSet.pair]

/-- The ordered pair of two variables belongs to a third one. -/
lemma D.pm (i j k : ℕ) : D M fun v => ZFSet.pair (v i) (v j) ∈ v k := by
  have h1 : D M fun v => ∃ p ∈ M, p = ZFSet.pair (v i) (v j) ∧ p ∈ v k :=
    D.ex ((D.pair hM (i + 1) (j + 1) 0).and (D.mem 0 (k + 1)))
  refine h1.congr fun v hv => ?_
  constructor
  · rintro ⟨p, _, rfl, h⟩; exact h
  · intro h; exact ⟨_, pair_mem hM (hv i) (hv j), rfl, h⟩

lemma sepD {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {v : ℕ → ZFSet.{0}} (hv : ∀ n, v n ∈ M) {a : ZFSet.{0}}
    (ha : a ∈ M) : ∃ b ∈ M, ∀ x, x ∈ b ↔ x ∈ a ∧ P (cons x v) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨b, hb, h⟩ := hM.sep p v hv a ha
  refine ⟨b, hb, fun x => (h x).trans (and_congr_right fun hx => hp _ (cons_mem (hM.trans _ ha _ hx) hv))⟩

lemma collD {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {v : ℕ → ZFSet.{0}} (hv : ∀ n, v n ∈ M) {a : ZFSet.{0}}
    (ha : a ∈ M) (h' : ∀ x ∈ a, ∃ y ∈ M, P (cons y (cons x v))) :
    ∃ b ∈ M, ∀ x ∈ a, ∃ y ∈ b, P (cons y (cons x v)) := by
  obtain ⟨p, hp⟩ := h
  have h1 : ∀ x ∈ a, ∀ y ∈ M, (Sat M p (cons y (cons x v)) ↔ P (cons y (cons x v))) := fun x hx y hy =>
    hp _ (cons_mem hy (cons_mem (hM.trans _ ha _ hx) hv))
  obtain ⟨b, hb, h2⟩ := hM.coll p v hv a ha fun x hx => by
    obtain ⟨y, hy, h3⟩ := h' x hx
    exact ⟨y, hy, (h1 x hx y hy).2 h3⟩
  refine ⟨b, hb, fun x hx => ?_⟩
  obtain ⟨y, hy, h3⟩ := h2 x hx
  exact ⟨y, hy, (h1 x hx y (hM.trans _ hb _ hy)).1 h3⟩

/-- The image of a set under a definable function. -/
lemma image_mem {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {v : ℕ → ZFSet.{0}} (hv : ∀ n, v n ∈ M) {a : ZFSet.{0}}
    (ha : a ∈ M) (h' : ∀ x ∈ a, ∃ y ∈ M, ∀ z ∈ M, (P (cons z (cons x v)) ↔ z = y)) :
    ∃ b ∈ M, ∀ z, z ∈ b ↔ z ∈ M ∧ ∃ x ∈ a, P (cons z (cons x v)) := by
  obtain ⟨b, hb, h1⟩ := collD hM h hv ha fun x hx => by
    obtain ⟨y, hy, h2⟩ := h' x hx
    exact ⟨y, hy, (h2 y hy).2 rfl⟩
  -- variables: z, a, v
  have h2 : D M fun w => ∃ x ∈ M, x ∈ w 1 ∧ P (cons (w 0) (cons x fun n => w (n + 2))) := by
    refine D.congr (D.ex ((D.mem 0 2).and (h.ren fun n => match n with | 0 => 1 | 1 => 0 | n + 2 => n + 3))) ?_
    intro w _
    refine exists_congr fun x => and_congr_right fun _ => and_congr Iff.rfl ?_
    have : (fun n => cons x w (match n with | 0 => 1 | 1 => 0 | n + 2 => n + 3)) =
        cons (w 0) (cons x fun n => w (n + 2)) := by
      funext n; rcases n with _ | _ | n <;> rfl
    rw [← this]
  obtain ⟨c, hc, h3⟩ := sepD hM h2 (cons_mem ha hv) hb
  refine ⟨c, hc, fun z => (h3 z).trans ?_⟩
  constructor
  · rintro ⟨hz, x, _, hx, h4⟩
    exact ⟨hM.trans _ hb _ hz, x, hx, h4⟩
  · rintro ⟨hz, x, hx, h4⟩
    refine ⟨?_, x, hM.trans _ ha _ hx, hx, h4⟩
    obtain ⟨y, hy, h5⟩ := h' x hx
    obtain ⟨y', hy', h6⟩ := h1 x hx
    rw [(h5 z hz).1 h4, ← (h5 y' (hM.trans _ hb _ hy')).1 h6]
    exact hy'

/-- The graph of a definable function on a set. -/
lemma graph_mem {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {v : ℕ → ZFSet.{0}} (hv : ∀ n, v n ∈ M) {a : ZFSet.{0}}
    (ha : a ∈ M) (h' : ∀ x ∈ a, ∃ y ∈ M, ∀ z ∈ M, (P (cons z (cons x v)) ↔ z = y)) :
    ∃ b ∈ M, ∀ z, z ∈ b ↔ ∃ x ∈ a, ∃ y ∈ M, P (cons y (cons x v)) ∧ z = ZFSet.pair x y := by
  have h2 : D M fun w => ∃ y ∈ M, P (cons y fun n => w (n + 1)) ∧ w 0 = ZFSet.pair (w 1) y := by
    refine D.congr (D.ex ((h.ren fun n => match n with | 0 => 0 | n + 1 => n + 2).and (D.pair hM 2 0 1))) ?_
    intro w _
    refine exists_congr fun x => and_congr_right fun _ => and_congr ?_ Iff.rfl
    have : (fun n => cons x w (match n with | 0 => 0 | n + 1 => n + 2)) = cons x fun n => w (n + 1) := by
      funext n; rcases n with _ | n <;> rfl
    rw [← this]
  obtain ⟨b, hb, h3⟩ := image_mem hM h2 hv ha fun x hx => by
    obtain ⟨y, hy, h4⟩ := h' x hx
    refine ⟨ZFSet.pair x y, pair_mem hM (hM.trans _ ha _ hx) hy, fun z _ => ?_⟩
    constructor
    · rintro ⟨y', hy', h5, h6⟩
      rw [← (h4 y' hy').1 h5]; exact h6
    · rintro rfl
      exact ⟨y, hy, (h4 y hy).2 rfl, rfl⟩
  refine ⟨b, hb, fun z => (h3 z).trans ?_⟩
  constructor
  · rintro ⟨_, x, hx, y, hy, h5, h6⟩; exact ⟨x, hx, y, hy, h5, h6⟩
  · rintro ⟨x, hx, y, hy, h5, rfl⟩
    exact ⟨pair_mem hM (hM.trans _ ha _ hx) hy, x, hx, y, hy, h5, rfl⟩

end Def

/-! ### Ordinals and relations in M -/

noncomputable abbrev o (x : Or) : ZFSet.{0} := x.toZFSet

lemma mem_o {x : ZFSet.{0}} {b : Or} : x ∈ o b ↔ ∃ a < b, x = o a := by
  rw [Ordinal.mem_toZFSet_iff]
  exact exists_congr fun a => and_congr_right fun _ => eq_comm

lemma o_mem {a b : Or} : o a ∈ o b ↔ a < b := Ordinal.toZFSet_mem_toZFSet_iff
lemma o_inj {a b : Or} (h : o a = o b) : a = b := Ordinal.toZFSet_injective h

lemma o_sub {a b : Or} (h : a ≤ b) : o a ⊆ o b := by
  intro z hz
  obtain ⟨c, hc, rfl⟩ := mem_o.1 hz
  exact o_mem.2 (hc.trans_le h)


lemma exists_least {S : Set Or} (h : S.Nonempty) : ∃ a ∈ S, ∀ b < a, b ∉ S := by
  obtain ⟨a, ha, h1⟩ := WellFounded.has_min (wellFounded_lt (α := Or)) S h
  exact ⟨a, ha, fun b hb hS => h1 b hS hb⟩

section Tools
variable {M : Set ZFSet.{0}} (hM : InnerZF M)
include hM

lemma union_mem {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : x ∪ y ∈ M := by
  have := hM.union _ (hM.pair x hx y hy)
  rwa [show ZFSet.sUnion {x, y} = x ∪ y by ext z; simp] at this

lemma prod_mem {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) :
    ∃ c ∈ M, ∀ u ∈ x, ∀ w ∈ y, ZFSet.pair u w ∈ c := by
  obtain ⟨p, hp, h1⟩ := hM.power _ (union_mem hM hx hy)
  obtain ⟨q, hq, h2⟩ := hM.power _ hp
  refine ⟨q, hq, fun u hu w hw => ?_⟩
  have huM := hM.trans _ hx _ hu
  have hwM := hM.trans _ hy _ hw
  refine h2 _ (pair_mem hM huM hwM) ?_
  intro z hz
  simp only [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
  rcases hz with rfl | rfl
  · refine h1 _ (sing_mem hM huM) ?_
    intro t ht
    rw [ZFSet.mem_singleton] at ht
    rw [ht]; exact ZFSet.mem_union.2 (Or.inl hu)
  · refine h1 _ (hM.pair _ huM _ hwM) ?_
    intro t ht
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ZFSet.mem_union.2 (Or.inl hu)
    · exact ZFSet.mem_union.2 (Or.inr hw)

lemma D.sub (i j : ℕ) : D M fun v => v i ⊆ v j := by
  refine D.congr (((D.mem 0 (i + 1)).imp (D.mem 0 (j + 1))).all) fun v hv => ?_
  exact ⟨fun h z hz => h z (hM.trans _ (hv i) _ hz) hz, fun h z _ hz => h hz⟩

/-- A definable relation between two sets in M is coded in M. -/
lemma rel_mem {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {v : ℕ → ZFSet.{0}} (hv : ∀ n, v n ∈ M) {a b : ZFSet.{0}}
    (ha : a ∈ M) (hb : b ∈ M) :
    ∃ f ∈ M, ∀ x y, ZFSet.pair x y ∈ f ↔ x ∈ a ∧ y ∈ b ∧ P (cons y (cons x v)) := by
  obtain ⟨c, hc, h1⟩ := prod_mem hM ha hb
  have h2 : D M fun w => ∃ x ∈ M, ∃ y ∈ M, w 0 = ZFSet.pair x y ∧ x ∈ w 1 ∧ y ∈ w 2 ∧
      P (cons y (cons x fun n => w (n + 3))) := by
    refine D.congr (D.ex (D.ex ((D.pair hM 1 0 2).and ((D.mem 1 3).and ((D.mem 0 4).and
      (h.ren fun n => match n with | 0 => 0 | 1 => 1 | n + 2 => n + 5)))))) ?_
    intro w _
    refine exists_congr fun x => and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => ?_
    have : (fun n => cons y (cons x w) (match n with | 0 => 0 | 1 => 1 | n + 2 => n + 5)) =
        cons y (cons x fun n => w (n + 3)) := by
      funext n; rcases n with _ | _ | n <;> rfl
    rw [← this]
    exact Iff.rfl
  obtain ⟨f, hf, h3⟩ := sepD hM h2 (cons_mem ha (cons_mem hb hv)) hc
  refine ⟨f, hf, fun x y => (h3 _).trans ?_⟩
  constructor
  · rintro ⟨_, x', _, y', _, h4, h5, h6, h7⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h4
    exact ⟨h5, h6, h7⟩
  · rintro ⟨h5, h6, h7⟩
    exact ⟨h1 x h5 y h6, x, hM.trans _ ha _ h5, y, hM.trans _ hb _ h6, rfl, h5, h6, h7⟩

lemma o_lt {a b : Or} (h : a < b) (hb : o b ∈ M) : o a ∈ M := hM.trans _ hb _ (o_mem.2 h)

lemma o_le {a b : Or} (h : a ≤ b) (hb : o b ∈ M) : o a ∈ M := by
  rcases h.eq_or_lt with rfl | h
  · exact hb
  · exact o_lt hM h hb

lemma o_succ {a : Or} (h : o a ∈ M) : o (a + 1) ∈ M := by
  have h1 := union_mem hM h (sing_mem hM h)
  have h2 : o (a + 1) = o a ∪ {o a} := by
    ext z
    rw [ZFSet.mem_union, ZFSet.mem_singleton, mem_o, mem_o]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases (Order.lt_add_one_iff.1 hb).eq_or_lt with rfl | hb
      · exact Or.inr rfl
      · exact Or.inl ⟨b, hb, rfl⟩
    · rintro (⟨b, hb, rfl⟩ | rfl)
      · exact ⟨b, hb.trans (lt_add_one a), rfl⟩
      · exact ⟨a, lt_add_one a, rfl⟩
  rw [h2]; exact h1

lemma D.isOrd (i : ℕ) : D M fun v => IsOrd (v i) := by
  have h : D M fun v => (∀ y ∈ M, y ∈ v i → ∀ z ∈ M, z ∈ y → z ∈ v i) ∧
      ∀ y ∈ M, y ∈ v i → ∀ z ∈ M, z ∈ y → ∀ u ∈ M, u ∈ z → u ∈ y :=
    ((D.mem 0 (i + 1)).imp ((D.mem 0 1).imp (D.mem 0 (i + 2))).all).all.and
      ((D.mem 0 (i + 1)).imp ((D.mem 0 1).imp ((D.mem 0 1).imp (D.mem 0 2)).all).all).all
  refine h.congr fun v hv => ?_
  constructor
  · intro h
    have h1 : (v i).IsOrdinal := by
      refine ⟨fun y hy z hz => ?_, fun {u z y} hu hz hy => ?_⟩
      · have hyM := hM.trans _ (hv i) _ hy
        exact h.1 y hyM hy z (hM.trans _ hyM _ hz) hz
      · have hyM := hM.trans _ (hv i) _ hy
        have hzM := hM.trans _ hyM _ hz
        exact h.2 y hyM hy z hzM hz u (hM.trans _ hzM _ hu) hu
    exact ⟨(v i).rank, h1.toZFSet_rank_eq.symm⟩
  · rintro ⟨b, hb⟩
    rw [hb]
    constructor
    · intro y _ hy z _ hz
      obtain ⟨c, hc, rfl⟩ := mem_o.1 hy
      exact o_sub hc.le hz
    · intro y _ hy z _ hz u _ hu
      obtain ⟨c, hc, rfl⟩ := mem_o.1 hy
      obtain ⟨d, hd, rfl⟩ := mem_o.1 hz
      exact o_sub hd.le hu

/-- The ordinals in a set are bounded in M. -/
lemma sup_mem {b : ZFSet.{0}} (hb : b ∈ M) : ∃ l : Or, o l ∈ M ∧ ∀ a : Or, o a ∈ b → a ≤ l := by
  obtain ⟨c, hc, h⟩ := sepD hM (D.isOrd hM 0) (v := fun _ => b) (fun _ => hb) hb
  have hu := hM.union _ hc
  have h1 : (ZFSet.sUnion c).IsOrdinal := by
    refine ⟨fun y hy z hz => ?_, fun {u z y} hu hz hy => ?_⟩
    · obtain ⟨w, hw, hy⟩ := ZFSet.mem_sUnion.1 hy
      obtain ⟨_, d, hd⟩ := (h w).1 hw
      replace hd : w = o d := hd
      subst hd
      obtain ⟨e, he, rfl⟩ := mem_o.1 hy
      exact ZFSet.mem_sUnion.2 ⟨_, hw, o_sub he.le hz⟩
    · obtain ⟨w, hw, hy⟩ := ZFSet.mem_sUnion.1 hy
      obtain ⟨_, d, hd⟩ := (h w).1 hw
      replace hd : w = o d := hd
      subst hd
      obtain ⟨e, he, rfl⟩ := mem_o.1 hy
      obtain ⟨g, hg, rfl⟩ := mem_o.1 hz
      exact o_sub hg.le hu
  have h2 : ZFSet.sUnion c = o (ZFSet.sUnion c).rank := h1.toZFSet_rank_eq.symm
  refine ⟨(ZFSet.sUnion c).rank, by rw [← h2]; exact hu, fun a ha => ?_⟩
  by_contra h3
  have h4 : o (ZFSet.sUnion c).rank ∈ ZFSet.sUnion c :=
    ZFSet.mem_sUnion.2 ⟨o a, (h _).2 ⟨ha, a, rfl⟩, o_mem.2 (not_le.1 h3)⟩
  rw [← h2] at h4
  exact ZFSet.mem_irrefl _ h4


end Tools

/-! ### Natural numbers in M and recursion -/

lemma mem_om {x : ZFSet.{0}} : x ∈ o Ordinal.omega0 ↔ ∃ n : ℕ, x = o n := by
  rw [mem_o]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, Ordinal.nat_lt_omega0 n, rfl⟩

lemma nat_inj {m n : ℕ} (h : o (m : Or) = o (n : Or)) : m = n := by exact_mod_cast o_inj h

section Om
variable {M : Set ZFSet.{0}} (hM : InnerZF M)
include hM

lemma nat_mem (n : ℕ) : o (n : Or) ∈ M := hM.trans _ hM.omega _ (mem_om.2 ⟨n, rfl⟩)

omit hM in
def Suc (M : Set ZFSet.{0}) (x y : ZFSet.{0}) : Prop := ∀ z ∈ M, (z ∈ y ↔ (z ∈ x ∨ z = x))

omit hM in
lemma D.suc (i j : ℕ) : D M fun v => Suc M (v i) (v j) :=
  ((D.mem 0 (j + 1)).iff ((D.mem 0 (i + 1)).or (D.eq 0 (i + 1)))).all

lemma suc_iff {n : ℕ} {y : ZFSet.{0}} (hy : y ∈ M) : Suc M (o (n : Or)) y ↔ y = o ((n + 1 : ℕ) : Or) := by
  have key : ∀ z, z ∈ o ((n + 1 : ℕ) : Or) ↔ (z ∈ o (n : Or) ∨ z = o (n : Or)) := by
    intro z
    rw [mem_o, mem_o]
    push_cast
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases (Order.lt_add_one_iff.1 hb).eq_or_lt with rfl | hb
      · exact Or.inr rfl
      · exact Or.inl ⟨b, hb, rfl⟩
    · rintro (⟨b, hb, rfl⟩ | rfl)
      · exact ⟨b, hb.trans (lt_add_one _), rfl⟩
      · exact ⟨_, lt_add_one _, rfl⟩
  constructor
  · intro h
    exact (ext_mem hM hy (nat_mem hM _)).2 fun z hz => (h z hz).trans (key z).symm
  · rintro rfl z _; exact key z

omit hM in
/-- S contains the pair of 0 and b and is closed under the step given by P. -/
def Clo (M : Set ZFSet.{0}) (P : (ℕ → ZFSet.{0}) → Prop) (u : ℕ → ZFSet.{0}) (z0 b B S : ZFSet.{0}) : Prop :=
  ZFSet.pair z0 b ∈ S ∧ ∀ k ∈ M, ∀ y ∈ M, ∀ k' ∈ M, ∀ y' ∈ M, ZFSet.pair k y ∈ S → Suc M k k' → y' ∈ B →
    P (cons y' (cons y u)) → ZFSet.pair k' y' ∈ S

lemma rec_mem {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {u : ℕ → ZFSet.{0}} (hu : ∀ n, u n ∈ M) {B : ZFSet.{0}}
    (hB : B ∈ M) (q : ℕ → ZFSet.{0}) (hq : ∀ n, q n ∈ B)
    (hs : ∀ n, ∀ y ∈ M, (P (cons y (cons (q n) u)) ↔ y = q (n + 1))) :
    ∃ G ∈ M, ∀ x y, ZFSet.pair x y ∈ G ↔ ∃ n : ℕ, x = o n ∧ y = q n := by
  have hqM : ∀ n, q n ∈ M := fun n => hM.trans _ hB _ (hq n)
  -- variables: y, x, z0, b, B, u
  have hD : D M fun v => ∀ S ∈ M, Clo M P (fun n => v (n + 5)) (v 2) (v 3) (v 4) S → ZFSet.pair (v 1) (v 0) ∈ S := by
    have h1 : D M fun v => Clo M P (fun n => v (n + 6)) (v 3) (v 4) (v 5) (v 0) := by
      refine (D.pm hM 3 4 0).and ?_
      have h2 : D M fun v => ZFSet.pair (v 3) (v 2) ∈ v 4 → Suc M (v 3) (v 1) → v 0 ∈ v 9 →
          P (cons (v 0) (cons (v 2) fun n => v (n + 10))) → ZFSet.pair (v 1) (v 0) ∈ v 4 := by
        refine (D.pm hM 3 2 4).imp ((D.suc 3 1).imp ((D.mem 0 9).imp (D.imp ?_ (D.pm hM 1 0 4))))
        refine (h.ren fun n => match n with | 0 => 0 | 1 => 2 | n + 2 => n + 10).congr fun w _ => ?_
        have : (fun n => w (match n with | 0 => 0 | 1 => 2 | n + 2 => n + 10)) =
            cons (w 0) (cons (w 2) fun n => w (n + 10)) := by
          funext n; rcases n with _ | _ | n <;> rfl
        rw [← this]
      exact h2.all.all.all.all
    exact (h1.imp (D.pm hM 2 1 0)).all
  obtain ⟨G, hG, h1⟩ := rel_mem hM hD (v := cons (o (0 : ℕ)) (cons (q 0) (cons B u)))
    (cons_mem (nat_mem hM 0) (cons_mem (hqM 0) (cons_mem hB hu))) hM.omega hB
  replace h1 : ∀ x y, ZFSet.pair x y ∈ G ↔ x ∈ o Ordinal.omega0 ∧ y ∈ B ∧
      ∀ S ∈ M, Clo M P u (o (0 : ℕ)) (q 0) B S → ZFSet.pair x y ∈ S := h1
  have hcl : Clo M P u (o (0 : ℕ)) (q 0) B G := by
    refine ⟨(h1 _ _).2 ⟨mem_om.2 ⟨0, rfl⟩, hq 0, fun S _ hS => hS.1⟩, ?_⟩
    intro k hk y hy k' hk' y' hy' h2 h3 h4 h5
    obtain ⟨h6, h7, h8⟩ := (h1 _ _).1 h2
    refine (h1 _ _).2 ⟨?_, h4, fun S hS hc => hc.2 k hk y hy k' hk' y' hy' (h8 S hS hc) h3 h4 h5⟩
    obtain ⟨n, rfl⟩ := mem_om.1 h6
    exact mem_om.2 ⟨n + 1, (suc_iff hM hk').1 h3⟩
  have hsub : ∀ n : ℕ, ZFSet.pair (o n) (q n) ∈ G := by
    intro n
    induction n with
    | zero => exact hcl.1
    | succ n ih =>
      exact hcl.2 _ (nat_mem hM n) _ (hqM n) _ (nat_mem hM _) _ (hqM _) ih ((suc_iff hM (nat_mem hM _)).2 rfl) (hq _)
        ((hs n _ (hqM _)).2 rfl)
  have huniq : ∀ n : ℕ, ∀ y, ZFSet.pair (o n) y ∈ G → y = q n := by
    intro n
    induction n with
    | zero =>
      intro y hy
      by_contra hne
      have hyM := (of_pair_mem hM (hM.trans _ hG _ hy)).2
      obtain ⟨S, hS, h2⟩ := sepD hM (P := fun v => ¬ v 0 = v 1) (D.eq 0 1).neg (v := fun _ => ZFSet.pair (o (0 : ℕ)) y)
        (fun _ => pair_mem hM (nat_mem hM 0) hyM) hG
      replace h2 : ∀ x, x ∈ S ↔ x ∈ G ∧ ¬ x = ZFSet.pair (o (0 : ℕ)) y := h2
      have h3 : Clo M P u (o (0 : ℕ)) (q 0) B S := by
        refine ⟨(h2 _).2 ⟨hcl.1, fun h => hne (ZFSet.pair_injective h).2.symm⟩, ?_⟩
        intro k hk z hz k' hk' z' hz' h4 h5 h6 h7
        have h8 := ((h2 _).1 h4).1
        refine (h2 _).2 ⟨hcl.2 k hk z hz k' hk' z' hz' h8 h5 h6 h7, fun h => ?_⟩
        obtain ⟨m, rfl⟩ := mem_om.1 ((h1 _ _).1 h8).1
        have h9 := (ZFSet.pair_injective h).1
        rw [(suc_iff hM hk').1 h5] at h9
        exact absurd (nat_inj h9) (Nat.succ_ne_zero m)
      exact ((h2 _).1 (((h1 _ _).1 hy).2.2 S hS h3)).2 rfl
    | succ n ih =>
      intro y hy
      by_contra hne
      have hyM := (of_pair_mem hM (hM.trans _ hG _ hy)).2
      obtain ⟨S, hS, h2⟩ := sepD hM (P := fun v => ¬ v 0 = v 1) (D.eq 0 1).neg
        (v := fun _ => ZFSet.pair (o ((n + 1 : ℕ) : Or)) y) (fun _ => pair_mem hM (nat_mem hM _) hyM) hG
      replace h2 : ∀ x, x ∈ S ↔ x ∈ G ∧ ¬ x = ZFSet.pair (o ((n + 1 : ℕ) : Or)) y := h2
      have h3 : Clo M P u (o (0 : ℕ)) (q 0) B S := by
        refine ⟨(h2 _).2 ⟨hcl.1, fun h => ?_⟩, ?_⟩
        · exact absurd (nat_inj (ZFSet.pair_injective h).1) (Nat.succ_ne_zero n).symm
        intro k hk z hz k' hk' z' hz' h4 h5 h6 h7
        have h8 := ((h2 _).1 h4).1
        refine (h2 _).2 ⟨hcl.2 k hk z hz k' hk' z' hz' h8 h5 h6 h7, fun h => ?_⟩
        obtain ⟨m, rfl⟩ := mem_om.1 ((h1 _ _).1 h8).1
        obtain ⟨h9, h10⟩ := ZFSet.pair_injective h
        rw [(suc_iff hM hk').1 h5] at h9
        obtain rfl : m = n := Nat.succ_injective (nat_inj h9)
        rw [ih z h8] at h7
        exact hne (h10.symm.trans ((hs m _ hz').1 h7))
      exact ((h2 _).1 (((h1 _ _).1 hy).2.2 S hS h3)).2 rfl
  refine ⟨G, hG, fun x y => ⟨fun h2 => ?_, ?_⟩⟩
  · obtain ⟨n, rfl⟩ := mem_om.1 ((h1 _ _).1 h2).1
    exact ⟨n, rfl, huniq n y h2⟩
  · rintro ⟨n, rfl, rfl⟩; exact hsub n

omit hM in
/-- An enumeration of the pairs of natural numbers. -/
def walk : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => match walk n with
    | (0, b) => (b + 1, 0)
    | (a + 1, b) => (a, b + 1)

omit hM in
lemma walk_surj : ∀ s a b : ℕ, a + b = s → ∃ n, walk n = (a, b) := by
  intro s
  induction s with
  | zero => intro a b h; exact ⟨0, by simp [walk]; omega⟩
  | succ s ih =>
    have h0 : ∃ n, walk n = (s + 1, 0) := by
      obtain ⟨n, hn⟩ := ih 0 s (by omega)
      exact ⟨n + 1, by simp [walk, hn]⟩
    intro a b
    induction b generalizing a with
    | zero => intro h; obtain rfl : a = s + 1 := by omega
              exact h0
    | succ b ihb =>
      intro h
      obtain ⟨n, hn⟩ := ihb (a + 1) (by omega)
      exact ⟨n + 1, by simp [walk, hn]⟩

noncomputable def wq (n : ℕ) : ZFSet.{0} := ZFSet.pair (o ((walk n).1 : Or)) (o ((walk n).2 : Or))

/-- The set of all pairs of natural numbers is countable in M. -/
lemma walk_mem : ∃ G ∈ M, ∀ x y, ZFSet.pair x y ∈ G ↔ ∃ n : ℕ, x = o n ∧ y = wq n := by
  obtain ⟨B, hB, h1⟩ := prod_mem hM hM.omega hM.omega
  -- variables: y', y, z0
  have hD : D M fun v => ∃ a ∈ M, ∃ b ∈ M, ∃ b' ∈ M, v 1 = ZFSet.pair a b ∧ Suc M b b' ∧
      ((a = v 2 ∧ v 0 = ZFSet.pair b' (v 2)) ∨ ∃ a' ∈ M, Suc M a' a ∧ v 0 = ZFSet.pair a' b') :=
    D.ex (D.ex (D.ex ((D.pair hM 2 1 4).and ((D.suc 1 0).and
      (((D.eq 2 5).and (D.pair hM 0 5 3)).or (D.ex ((D.suc 0 3).and (D.pair hM 0 1 4))))))))
  refine rec_mem hM hD (u := fun _ => o (0 : ℕ)) (fun _ => nat_mem hM 0) hB wq
    (fun n => h1 _ (mem_om.2 ⟨_, rfl⟩) _ (mem_om.2 ⟨_, rfl⟩)) fun n y hy => ?_
  show (∃ a ∈ M, ∃ b ∈ M, ∃ b' ∈ M, wq n = ZFSet.pair a b ∧ Suc M b b' ∧
      ((a = o (0 : ℕ) ∧ y = ZFSet.pair b' (o (0 : ℕ))) ∨ ∃ a' ∈ M, Suc M a' a ∧ y = ZFSet.pair a' b')) ↔ _
  rcases hw : walk n with ⟨_ | a, b⟩
  · have e1 : wq n = ZFSet.pair (o (0 : ℕ)) (o (b : Or)) := by simp only [wq, hw]
    have e2 : wq (n + 1) = ZFSet.pair (o ((b + 1 : ℕ) : Or)) (o (0 : ℕ)) := by simp only [wq, walk, hw]
    rw [e1, e2]
    constructor
    · rintro ⟨a', _, b0, _, b', hb', h2, h3, h4⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h2
      have h5 := (suc_iff hM hb').1 h3
      subst h5
      rcases h4 with ⟨_, h4⟩ | ⟨a', _, h5, _⟩
      · exact h4
      · exfalso
        have h6 : a' ∈ o ((0 : ℕ) : Or) := (h5 a' ‹_›).2 (Or.inr rfl)
        obtain ⟨c, hc, _⟩ := mem_o.1 h6
        simp at hc
    · rintro rfl
      exact ⟨_, nat_mem hM 0, _, nat_mem hM b, _, nat_mem hM (b + 1), rfl, (suc_iff hM (nat_mem hM _)).2 rfl,
        Or.inl ⟨rfl, rfl⟩⟩
  · have e1 : wq n = ZFSet.pair (o ((a + 1 : ℕ) : Or)) (o (b : Or)) := by simp only [wq, hw]
    have e2 : wq (n + 1) = ZFSet.pair (o (a : Or)) (o ((b + 1 : ℕ) : Or)) := by simp only [wq, walk, hw]
    rw [e1, e2]
    constructor
    · rintro ⟨a', _, b0, _, b', hb', h2, h3, h4⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h2
      have h5 := (suc_iff hM hb').1 h3
      subst h5
      rcases h4 with ⟨h4, _⟩ | ⟨a', ha', h5, h6⟩
      · exact absurd (nat_inj h4) (Nat.succ_ne_zero a)
      · have h7 : a' ∈ o ((a + 1 : ℕ) : Or) := (h5 a' ha').2 (Or.inr rfl)
        have h8 : a' ∈ o Ordinal.omega0 := by
          obtain ⟨c, hc, rfl⟩ := mem_o.1 h7
          exact o_mem.2 (hc.trans (Ordinal.nat_lt_omega0 _))
        obtain ⟨m, rfl⟩ := mem_om.1 h8
        have h9 := (suc_iff hM (nat_mem hM _)).1 h5
        obtain rfl : a = m := Nat.succ_injective (nat_inj h9)
        exact h6
    · rintro rfl
      exact ⟨_, nat_mem hM (a + 1), _, nat_mem hM b, _, nat_mem hM (b + 1), rfl, (suc_iff hM (nat_mem hM _)).2 rfl,
        Or.inr ⟨_, nat_mem hM a, (suc_iff hM (nat_mem hM _)).2 rfl, rfl⟩⟩

end Om

/-! ### Reals -/

theorem red_iff {x y : ℕ → ℕ} : Red x y ↔
    Nat.RecursiveIn {fun n => Part.some (y n)} (fun n => Part.some (x n)) := by
  unfold Red TuringReducible
  exact RecursiveIn.iff_nat

theorem red_trans {x y z : ℕ → ℕ} (h1 : Red x y) (h2 : Red y z) : Red x z :=
  TuringReducible.trans h1 h2

/-- Countably many reals have an upper bound. -/
theorem red_join (f : ℕ → ℕ → ℕ) : ∃ r, ∀ n, Red (f n) r := by
  refine ⟨fun m => f m.unpair.1 m.unpair.2, fun i => ?_⟩
  rw [red_iff]
  have h1 : Nat.Partrec (fun n => Part.some (Nat.pair i n)) :=
    Nat.Partrec.of_primrec ((Nat.Primrec.const i).pair Nat.Primrec.id)
  have h2 : Nat.RecursiveIn {fun m => Part.some (f m.unpair.1 m.unpair.2)} (fun m => Part.some (f m.unpair.1 m.unpair.2)) :=
    .oracle _ rfl
  refine (h2.comp h1.recursiveIn).of_eq fun n => ?_
  simp

/-- Numbers of formulas. -/
def num : Fm → ℕ
  | .mem i j => 5 * Nat.pair i j
  | .eq i j => 5 * Nat.pair i j + 1
  | .neg p => 5 * num p + 2
  | .and p q => 5 * Nat.pair (num p) (num q) + 3
  | .all p => 5 * num p + 4

theorem num_inj : ∀ p q, num p = num q → p = q := by
  intro p
  induction p with
  | mem i j =>
    intro q h
    cases q with
    | mem i' j' =>
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 (show Nat.pair i j = Nat.pair i' j' by simp only [num] at h; omega)
      rfl
    | _ => simp only [num] at h; omega
  | eq i j =>
    intro q h
    cases q with
    | eq i' j' =>
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 (show Nat.pair i j = Nat.pair i' j' by simp only [num] at h; omega)
      rfl
    | _ => simp only [num] at h; omega
  | neg p ih =>
    intro q h
    cases q with
    | neg q => rw [ih q (by simp only [num] at h; omega)]
    | _ => simp only [num] at h; omega
  | and p p' ih ih' =>
    intro q h
    cases q with
    | and q q' =>
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 (show Nat.pair (num p) (num p') = Nat.pair (num q) (num q') by
        simp only [num] at h; omega)
      rw [ih q h1, ih' q' h2]
    | _ => simp only [num] at h; omega
  | all p ih =>
    intro q h
    cases q with
    | all q => rw [ih q (by simp only [num] at h; omega)]
    | _ => simp only [num] at h; omega

section One
variable {A : Set ZFSet.{0}}

theorem one_cone (A : Set ZFSet.{0}) : ∃ r, ∀ s, Red r s → ∀ p ∈ IIMT A, Valid (Mod A s) p := by
  classical
  have h : ∀ p : Fm, ∃ r, p ∈ IIMT A → ∀ s, Red r s → Valid (Mod A s) p := by
    intro p
    by_cases hp : p ∈ IIMT A
    · obtain ⟨r, hr⟩ := hp; exact ⟨r, fun _ => hr⟩
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  choose f hf using h
  obtain ⟨r, hr⟩ := red_join fun n => if h : ∃ p, num p = n then f h.choose else fun _ => 0
  refine ⟨r, fun s hs p hp => hf p hp s ?_⟩
  have h1 : ∃ q, num q = num p := ⟨p, rfl⟩
  have h2 := hr (num p)
  simp only [h1, dif_pos] at h2
  rw [num_inj _ _ h1.choose_spec] at h2
  exact red_trans h2 hs

theorem mod_ne (A : Set ZFSet.{0}) (s : ℕ → ℕ) : (Mod A s).Nonempty := ⟨_, fun _ hK => hK.zf.omega⟩

end One

/-! ### Change of the coding -/

section Tra
variable {S : ℕ → Type} {sat : (l : ℕ) → ZFSet.{0} → S l → Prop}

open Classical in
/-- The real that translates the coding i to the coding i'. -/
noncomputable def tran (i i' : (l : ℕ) → S l → ℕ) (k : ℕ) : ℕ :=
  if h : ∃ f, i (walk k).1 f = (walk k).2 then i' _ h.choose + 1 else 0

lemma tran_eq {i i' : (l : ℕ) → S l → ℕ} (hi : ∀ l, Function.Injective (i l)) {k l : ℕ} {f : S l}
    (h : walk k = (l, i l f)) : tran i i' k = i' l f + 1 := by
  have key : ∀ w : ℕ × ℕ, w = (l, i l f) → ∀ h : ∃ f, i w.1 f = w.2, i' _ h.choose = i' l f := by
    rintro w rfl h
    rw [hi l h.choose_spec]
  have h1 : ∃ f, i (walk k).1 f = (walk k).2 := by rw [h]; exact ⟨f, rfl⟩
  unfold tran
  rw [dif_pos h1, key _ h h1]

lemma tran_succ {i i' : (l : ℕ) → S l → ℕ} {k m : ℕ} (h : tran i i' k = m + 1) :
    ∃ f, i (walk k).1 f = (walk k).2 ∧ i' (walk k).1 f = m := by
  unfold tran at h
  by_cases h1 : ∃ f, i (walk k).1 f = (walk k).2
  · rw [dif_pos h1] at h
    exact ⟨h1.choose, h1.choose_spec, Nat.succ_injective h⟩
  · rw [dif_neg h1] at h; exact absurd h.symm (Nat.succ_ne_zero m)

lemma transfer {i i' : (l : ℕ) → S l → ℕ} (hi : ∀ l, Function.Injective (i l)) {K : Set ZFSet.{0}} (hK : InnerZF K)
    (hx : Has K (tran i i')) (hA : ∀ x ∈ K, ∃ y ∈ K, ∀ z, z ∈ y ↔ z ∈ x ∧ z ∈ Code sat i) :
    ∀ x ∈ K, ∃ y ∈ K, ∀ z, z ∈ y ↔ z ∈ x ∧ z ∈ Code sat i' := by
  intro x hxK
  obtain ⟨X, hX, h1⟩ := hx
  replace h1 : ∀ z, z ∈ X ↔ ∃ n : ℕ, z = ZFSet.pair (o (n : Or)) (o (tran i i' n : Or)) := h1
  obtain ⟨G, hG, h2⟩ := walk_mem hK
  obtain ⟨P, hP, h3⟩ := prod_mem hK (hK.union _ (hK.union _ hxK)) hK.omega
  obtain ⟨Y, hY, h4⟩ := hA P hP
  -- variables: m, k, q, B, l, n, n', c, u, G, X, Y, omega
  have hD : D K fun v => ∃ c ∈ K, ∃ n' ∈ K, ∃ n ∈ K, ∃ l ∈ K, ∃ B ∈ K, ∃ q ∈ K, ∃ k ∈ K, ∃ m ∈ K,
      v 0 = ZFSet.pair c n' ∧ c = ZFSet.pair l B ∧ q = ZFSet.pair l n ∧ ZFSet.pair k q ∈ v 1 ∧ ZFSet.pair k m ∈ v 2 ∧
      Suc K n' m ∧ ZFSet.pair c n ∈ v 3 ∧ n' ∈ v 4 :=
    D.ex (D.ex (D.ex (D.ex (D.ex (D.ex (D.ex (D.ex ((D.pair hK 7 6 8).and ((D.pair hK 4 3 7).and ((D.pair hK 4 5 2).and
      ((D.pm hK 1 2 9).and ((D.pm hK 1 0 10).and ((D.suc 6 0).and ((D.pm hK 7 5 11).and (D.mem 6 12)))))))))))))))
  obtain ⟨y, hy, h5⟩ := sepD hK hD (v := cons G (cons X (cons Y fun _ => o Ordinal.omega0)))
    (cons_mem hG (cons_mem hX (cons_mem hY fun _ => hK.omega))) hxK
  replace h5 : ∀ u, u ∈ y ↔ u ∈ x ∧ ∃ c ∈ K, ∃ n' ∈ K, ∃ n ∈ K, ∃ l ∈ K, ∃ B ∈ K, ∃ q ∈ K, ∃ k ∈ K, ∃ m ∈ K,
      u = ZFSet.pair c n' ∧ c = ZFSet.pair l B ∧ q = ZFSet.pair l n ∧ ZFSet.pair k q ∈ G ∧ ZFSet.pair k m ∈ X ∧
      Suc K n' m ∧ ZFSet.pair c n ∈ Y ∧ n' ∈ o Ordinal.omega0 := h5
  refine ⟨y, hy, fun u => (h5 u).trans (and_congr_right fun hu => ?_)⟩
  constructor
  · rintro ⟨c, _, n', _, n, _, l, _, B, _, q, _, k, _, m, hm, rfl, rfl, rfl, h6, h7, h8, h9, h10⟩
    obtain ⟨k', rfl, h11⟩ := (h2 _ _).1 h6
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h11
    obtain ⟨k2, h12⟩ := (h1 _).1 h7
    obtain ⟨h13, rfl⟩ := ZFSet.pair_injective h12
    obtain rfl := nat_inj h13
    obtain ⟨m', rfl⟩ := mem_om.1 h10
    obtain ⟨f, hf1, hf2⟩ := tran_succ (nat_inj ((suc_iff hK hm).1 h8))
    obtain ⟨_, l', B', f', h14, h15⟩ := (h4 _).1 h9
    obtain ⟨h16, h17⟩ := ZFSet.pair_injective h15
    obtain ⟨h18, rfl⟩ := ZFSet.pair_injective h16
    have h19 : (walk k').1 = l' := nat_inj h18
    subst h19
    have h20 : (walk k').2 = i _ f' := nat_inj h17
    obtain rfl : f = f' := hi _ (hf1.trans h20)
    exact ⟨_, B, f, h14, by rw [hf2]⟩
  · rintro ⟨l, B, f, hs, rfl⟩
    have e1 := of_pair_mem hK (hK.trans _ hxK _ hu)
    have e2 := of_pair_mem hK e1.1
    obtain ⟨k, hk⟩ := walk_surj _ l (i l f) rfl
    have hw : wq k = ZFSet.pair (o (l : Or)) (o (i l f : Or)) := by simp only [wq, hk]
    refine ⟨_, e1.1, _, e1.2, _, nat_mem hK (i l f), _, e2.1, B, e2.2, _, pair_mem hK e2.1 (nat_mem hK (i l f)), _,
      nat_mem hK k, _, nat_mem hK (i' l f + 1), rfl, rfl, rfl, (h2 _ _).2 ⟨k, rfl, hw.symm⟩, (h1 _).2 ⟨k, ?_⟩,
      (suc_iff hK (nat_mem hK _)).2 rfl, (h4 _).2 ⟨?_, l, B, f, hs, rfl⟩, mem_om.2 ⟨_, rfl⟩⟩
    · rw [tran_eq hi hk]
    · refine h3 _ (ZFSet.mem_sUnion.2 ⟨{ZFSet.pair (l : Ordinal.{0}).toZFSet B, (i' l f : Ordinal.{0}).toZFSet},
        ZFSet.mem_sUnion.2 ⟨_, hu, ?_⟩, ?_⟩) _ (mem_om.2 ⟨_, rfl⟩)
      · have h6 : ∀ a b : ZFSet.{0}, ({a, b} : ZFSet.{0}) ∈ ZFSet.pair a b := fun a b => by simp [ZFSet.pair]
        exact h6 _ _
      · simp

theorem coding {i i' : (l : ℕ) → S l → ℕ} (hi : ∀ l, Function.Injective (i l)) (hi' : ∀ l, Function.Injective (i' l)) :
    ∃ r, ∀ s, Red r s → Mod (Code sat i) s = Mod (Code sat i') s := by
  obtain ⟨r, hr⟩ := red_join fun n => if n = 0 then tran i i' else tran i' i
  have h1 : Red (tran i i') r := hr 0
  have h2 : Red (tran i' i) r := hr 1
  refine ⟨r, fun s hs => ?_⟩
  have h3 : ∀ K, Inner (Code sat i) s K ↔ Inner (Code sat i') s K := by
    intro K
    constructor
    · intro h
      exact ⟨h.zf, h.ord, h.real, transfer hi h.zf (h.real _ (red_trans h1 hs)) h.amen⟩
    · intro h
      exact ⟨h.zf, h.ord, h.real, transfer hi' h.zf (h.real _ (red_trans h2 hs)) h.amen⟩
  ext x
  exact forall_congr' fun K => by rw [h3]

end Tra

theorem main :
    ∀ (S : ℕ → Type) (sat : (l : ℕ) → ZFSet.{0} → S l → Prop),
      -- the coding plays no role
      (∀ i i' : (l : ℕ) → S l → ℕ, (∀ l, Function.Injective (i l)) → (∀ l, Function.Injective (i' l)) →
        (∃ r, ∀ s, Red r s → Mod (Code sat i) s = Mod (Code sat i') s) ∧ IIMT (Code sat i) = IIMT (Code sat i')) ∧
      ∀ i : (l : ℕ) → S l → ℕ,
        -- the whole theory holds in all models above one real
        (∃ r, ∀ s, Red r s → ∀ p ∈ IIMT (Code sat i), Valid (Mod (Code sat i) s) p) ∧
        -- it is closed under logical consequence and consistent
        (∀ p, (∀ N : Set ZFSet.{0}, N.Nonempty → (∀ q ∈ IIMT (Code sat i), Valid N q) → Valid N p) →
          p ∈ IIMT (Code sat i)) ∧
        ∀ p, ¬ (p ∈ IIMT (Code sat i) ∧ Fm.neg p ∈ IIMT (Code sat i)) := by
  intro S sat
  have hsub : ∀ A B : Set ZFSet.{0}, (∃ r, ∀ s, Red r s → Mod A s = Mod B s) → IIMT A ⊆ IIMT B := by
    rintro A B ⟨r, hr⟩ p ⟨r', hr'⟩
    obtain ⟨t, ht⟩ := red_join fun n => if n = 0 then r else r'
    have h1 : Red r t := ht 0
    have h2 : Red r' t := ht 1
    refine ⟨t, fun s hs => ?_⟩
    rw [← hr s (red_trans h1 hs)]
    exact hr' s (red_trans h2 hs)
  refine ⟨fun i i' hi hi' => ⟨coding hi hi', subset_antisymm (hsub _ _ (coding hi hi')) (hsub _ _ (coding hi' hi))⟩,
    fun i => ⟨one_cone _, ?_, ?_⟩⟩
  · intro p hp
    obtain ⟨r, hr⟩ := one_cone (Code sat i)
    exact ⟨r, fun s hs => hp _ (mod_ne _ s) (hr s hs)⟩
  · rintro p ⟨h1, h2⟩
    obtain ⟨r, hr⟩ := one_cone (Code sat i)
    have h0 : Red r r := TuringReducible.refl _
    obtain ⟨x, hx⟩ := mod_ne (Code sat i) r
    exact hr r h0 _ h2 (fun _ => x) (fun _ => hx) (hr r h0 _ h1 (fun _ => x) fun _ => hx)

end OMA.P_mo_434670

theorem OMA.solution : type_of% @OMA.S_mo_434670.main := by
  exact OMA.P_mo_434670.main
