import OMAStatements.S_mo_284838
import Mathlib

open OMA.S_mo_284838
namespace OMA_Helpers
open Ordinal Cardinal
abbrev W := OmegaOne

theorem small (a : W) : Countable (Set.Iio a) := by
  apply mk_le_aleph0_iff.mp
  apply lt_aleph_one_iff.mp
  have h := lt_omega_iff_card_lt.mp (typein_lt_self a)
  rw [card_typein] at h
  exact h

theorem big : ℵ₀ < #W := by
  rw [show #W = ℵ_ 1 from (mk_toType _).trans (card_omega _)]
  exact aleph0_lt_aleph_one

theorem coding : Nonempty ((W × ℕ × ℕ) ↪ W) := by
  change #(W × ℕ × ℕ) ≤ #W
  simp only [mk_prod, Cardinal.lift_id, mk_nat, aleph0_mul_aleph0, mul_aleph0_eq big.le, le_refl]

theorem bounded {ι : Type} [Countable ι] (f : ι → W) : ∃ a : W, ∀ i, f i < a := by
  by_contra! h
  have hc : (Set.univ : Set W).Countable := by
    apply (Set.countable_iUnion (fun i => (show (Set.Iic (f i)).Countable by
      rw [← Set.Iio_insert]
      exact (show (Set.Iio (f i)).Countable from small _).insert _))).mono
    intro x _
    obtain ⟨i, hi⟩ := h x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  exact big.not_ge (mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hc))

theorem closure (f : W → ℕ → ℕ → W) :
    IsClubInOmegaOne {a | (∃ b, b < a) ∧ ∀ b < a, ∀ i j, f b i j < a} := by
  constructor
  · intro b
    have step (x : W) : ∃ y : W, x < y ∧ ∀ z < x, ∀ i j, f z i j < y := by
      have := small x
      obtain ⟨y, hy⟩ := bounded (fun p : Option (Set.Iio x × ℕ × ℕ) =>
        p.elim x (fun q => f q.1 q.2.1 q.2.2))
      exact ⟨y, hy none, fun z hz i j => hy (some (⟨z, hz⟩, i, j))⟩
    choose g hg using step
    let u : ℕ → W := Nat.rec b (fun _ x => g x)
    let s := {a : W | ∀ i, u i < a}
    have hs : s.Nonempty := bounded u
    let a := wellFounded_lt.min s hs
    have ha : ∀ i, u i < a := wellFounded_lt.min_mem s hs
    refine ⟨a, ⟨⟨b, ha 0⟩, ?_⟩, ha 0⟩
    intro z hz i j
    have hn : ¬ ∀ k, u k < z := fun h => (wellFounded_lt.not_lt_min s (show z ∈ s from h)) hz
    obtain ⟨k, hk⟩ := not_forall.mp hn
    have he : z < u (k+1) := lt_of_le_of_lt (le_of_not_gt hk) (hg (u k)).1
    exact ((hg (u (k+1))).2 z he i j).trans (ha (k+2))
  · intro a ha
    refine ⟨ha.1, ?_⟩
    intro z hz i j
    obtain ⟨y, hy, hzy, hya⟩ := ha.2 z hz
    exact (hy.2 z hzy i j).trans hya

structure Node where
  ht : W
  f : W → W
  tail : ∀ i, ht < i → f i = i

theorem Node.ext {x y : Node} (h : x.ht = y.ht) (k : x.f = y.f) : x = y := by
  cases x
  cases y
  simp_all

instance : PartialOrder Node where
  le x y := x.ht ≤ y.ht ∧ ∀ i ≤ x.ht, x.f i = y.f i
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans x y z h k := ⟨h.1.trans k.1, fun i hi =>
    (h.2 i hi).trans (k.2 i (hi.trans h.1))⟩
  le_antisymm x y h k := by
    refine Node.ext (le_antisymm h.1 k.1) (funext fun i => ?_)
    rcases le_or_gt i x.ht with hi|hi
    · exact h.2 i hi
    · exact (x.tail i hi).trans (y.tail i (lt_of_le_of_lt k.1 hi)).symm

variable {x y z : Node}

theorem under (h : x ≤ z) (k : y ≤ z) (e : x.ht ≤ y.ht) : x ≤ y :=
  ⟨e, fun i hi => (h.2 i hi).trans (k.2 i (hi.trans e)).symm⟩

theorem height_lt (h : x < y) : x.ht < y.ht :=
  lt_of_not_ge fun e => h.not_ge (under le_rfl h.le e)

abbrev RelN := ℕ → Node → Prop
abbrev Levels := W → ℕ → Node
abbrev Guess := W → ℕ → ℕ → Prop

def prev (L : Levels) (a : W) : RelN := fun i x => x.ht < a ∧ L x.ht i = x
def Old (R : RelN) (x : Node) := ∃ i, R i x
def Valid (S : Set W) (x : Node) : Prop :=
  ∀ i ≤ x.ht, i ∈ S → x.f i < i ∧ ∀ j < i, j ∈ S → x.f j ≠ x.f i
def Free (S : Set W) (F : Finset W) (x : Node) : Prop :=
  ∀ i ≤ x.ht, i ∈ S → x.f i ∉ F
def Ready (S : Set W) (a : W) (R : RelN) (x : Node) : Prop :=
  x.ht = a ∧ Valid S x ∧ ∀ b < a, ∃ y, Old R y ∧ y.ht = b ∧ y ≤ x
def Hit (P : Guess) (R : RelN) (n : ℕ) (x : Node) : Prop :=
  ∃ i, R i x ∧ P x.ht i n
def Seals (P : Guess) (R : RelN) (z : Node) : Prop :=
  ∀ n, ∃ x, Old R x ∧ x ≤ z ∧
    (Hit P R n x ∨ ∀ y, x ≤ y → ¬ Hit P R n y)

structure Stage (S : Set W) (a : W) (R : RelN) (P : Guess) (row : ℕ → Node) : Prop where
  ok : ∀ i, Ready S a R (row i)
  grow : ∀ x, Old R x → ∀ F, Free S F x → ∃ i, x ≤ row i ∧ Free S F (row i)
  block : a ∉ S → (∃ b, b < a) → ∃ i, Seals P R (row i)

structure Past (S : Set W) (a : W) (R : RelN) : Prop where
  low : ∀ x, Old R x → x.ht < a
  valid : ∀ x, Old R x → Valid S x
  down : ∀ x, Old R x → ∀ b < x.ht, ∃ y, Old R y ∧ y.ht = b ∧ y ≤ x
  grow : ∀ x, Old R x → ∀ b, x.ht < b → b < a → ∀ F, Free S F x →
    ∃ y, Old R y ∧ y.ht = b ∧ x ≤ y ∧ Free S F y

variable {S : Set W} {a : W} {R : RelN} {F : Finset W}

theorem past_of {L : Levels} {D : W → Guess}
    (h : ∀ b < a, Stage S b (prev L b) (D b) (L b)) : Past S a (prev L a) := by
  have liftOld {b} (hb : b < a) {x} (hx : Old (prev L b) x) : Old (prev L a) x := by
    obtain ⟨i, hi, he⟩ := hx
    exact ⟨i, hi.trans hb, he⟩
  have ok (x) (hx : Old (prev L a) x) : Ready S x.ht (prev L x.ht) x := by
    obtain ⟨i, hi, he⟩ := hx
    have h' := (h x.ht hi).ok i
    rw [he] at h'
    exact h'
  refine ⟨fun _ hx => hx.choose_spec.1, fun x hx => (ok x hx).2.1, ?_, ?_⟩
  · intro x hx b hb
    obtain ⟨y, hy, he, hl⟩ := (ok x hx).2.2 b hb
    exact ⟨y, liftOld hx.choose_spec.1 hy, he, hl⟩
  · intro x hx b hb ha F hf
    obtain ⟨i, _, he⟩ := hx
    obtain ⟨j, hj, hj'⟩ := (h b ha).grow x ⟨i, hb, he⟩ F hf
    have e := ((h b ha).ok j).1
    exact ⟨L b j, ⟨j, e.trans_lt ha, by rw [e]⟩, e, hj, hj'⟩

theorem sequence_nodes (H : Past S a R) (hx : Old R x) (hf : Free S F x) (P : Guess) :
    ∃ u : ℕ → Node, u 0 = x ∧ Monotone u ∧ (∀ n, Old R (u n) ∧ Free S F (u n)) ∧
      (∀ i < a, ∃ n, i ≤ (u n).ht) ∧
      ((∀ y, Old R y → Free S F y) → ∀ n,
        Hit P R n (u (n+1)) ∨ ∀ y, u (n+1) ≤ y → ¬ Hit P R n y) := by
  classical
  have : Nonempty (Set.Iio a) := ⟨⟨x.ht, H.low x hx⟩⟩
  have := small a
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio a)
  let U := {y // Old R y ∧ Free S F y}
  have step (n : ℕ) (v : U) : ∃ w : U, v.val ≤ w.val ∧ (e n).val ≤ w.val.ht ∧
      ((∀ y, Old R y → Free S F y) →
        Hit P R n w.val ∨ ∀ y, w.val ≤ y → ¬ Hit P R n y) := by
    obtain ⟨t, hv, ht⟩ : ∃ t : U, v.val ≤ t.val ∧ (e n).val ≤ t.val.ht := by
      rcases le_or_gt (e n).val v.val.ht with h|h
      · exact ⟨v, le_rfl, h⟩
      obtain ⟨y, hy, ey, vy, fy⟩ := H.grow _ v.property.1 _ h (e n).property F v.property.2
      exact ⟨⟨y, hy, fy⟩, vy, ey.ge⟩
    by_cases h : ∃ w : U, t.val ≤ w.val ∧ Hit P R n w.val
    · obtain ⟨w, hw, hw'⟩ := h
      exact ⟨w, hv.trans hw, ht.trans hw.1, fun _ => Or.inl hw'⟩
    refine ⟨t, hv, ht, fun ha => Or.inr fun y hy hit => ?_⟩
    have old : Old R y := ⟨hit.choose, hit.choose_spec.1⟩
    exact h ⟨⟨y, old, ha y old⟩, hy, hit⟩
  choose g hg using step
  let v : ℕ → U := Nat.rec ⟨x, hx, hf⟩ g
  refine ⟨fun n => (v n).val, rfl, monotone_nat_of_le_succ (fun n => (hg n (v n)).1),
    fun n => (v n).property, ?_, fun h n => (hg n (v n)).2.2 h⟩
  intro i hi
  obtain ⟨n, hn⟩ := he ⟨i, hi⟩
  have h := (hg n (v n)).2.1
  rw [hn] at h
  exact ⟨n+1, h⟩

theorem reserve (H : Past S a R) (hx : Old R x) (F : Finset W)
    (lim : ∀ i ∈ S, IsLimitPointOf Set.univ i) :
    ∃ d : W, x.ht < d ∧ (a ∈ S → d < a ∧ d ∉ F) ∧ (a ∉ S → d = a) := by
  by_cases ha : a ∈ S
  · have aux (G : Finset W) : ∃ d, x.ht < d ∧ d < a ∧ ∀ b ∈ G, b < a → b < d := by
      induction G using Finset.induction_on with
      | empty =>
        obtain ⟨d, _, hd, he⟩ := (lim a ha).2 _ (H.low x hx)
        exact ⟨d, hd, he, by simp⟩
      | @insert b G hb ih =>
        obtain ⟨d, hd, he, hg⟩ := ih
        by_cases h : b < a
        · obtain ⟨c, _, hc, ca⟩ := (lim a ha).2 _ (max_lt he h)
          obtain ⟨dc, bc⟩ := max_lt_iff.mp hc
          refine ⟨c, hd.trans dc, ca, ?_⟩
          intro i hi ia
          rcases Finset.mem_insert.mp hi with rfl|hi
          · exact bc
          · exact (hg i hi ia).trans dc
        · exact ⟨d, hd, he, by simpa [h] using hg⟩
    obtain ⟨d, hd, he, hg⟩ := aux F
    exact ⟨d, hd, fun _ => ⟨he, fun h => (hg d h he).false⟩, fun h => (h ha).elim⟩
  exact ⟨a, H.low x hx, fun h => (ha h).elim, fun _ => rfl⟩

theorem extend (H : Past S a R) (hx : Old R x) (hf : Free S F x) (P : Guess)
    (lim : ∀ i ∈ S, IsLimitPointOf Set.univ i) :
    ∃ z, Ready S a R z ∧ x ≤ z ∧ Free S F z ∧
      (a ∉ S → F = ∅ → Seals P R z) := by
  classical
  obtain ⟨d, xd, da, de⟩ := reserve H hx F lim
  have hf' : Free S (insert d F) x := by
    intro i hi hs h
    rcases Finset.mem_insert.mp h with e|e
    · exact (((H.valid x hx i hi hs).1.trans_le hi).trans xd).ne e
    exact hf i hi hs e
  obtain ⟨u, ux, hu, ho, hc, hp⟩ := sequence_nodes H hx hf' P
  let k (i : W) (h : i < a) := (hc i h).choose
  let z : Node := ⟨a, fun i => if h : i < a then (u (k i h)).f i else
      if i = a then d else i, by
    intro i hi
    simp [hi.not_gt, hi.ne']⟩
  have uz (n : ℕ) : u n ≤ z := by
    have low := H.low _ (ho n).1
    refine ⟨low.le, fun i hi => ?_⟩
    have ia := hi.trans_lt low
    dsimp only [z]
    rw [dif_pos ia]
    rcases le_total n (k i ia) with h|h
    · exact (hu h).2 i hi
    · exact ((hu h).2 i (hc i ia).choose_spec).symm
  have za : z.f a = d := by simp [z]
  have fr (i : W) (hi : i < a) (hs : i ∈ S) : z.f i ≠ d ∧ z.f i ∉ F := by
    obtain ⟨n, hn⟩ := hc i hi
    rw [← (uz n).2 i hn]
    simpa using (ho n).2 i hn hs
  refine ⟨z, ⟨rfl, ?_, ?_⟩, ux ▸ uz 0, ?_, ?_⟩
  · intro i hi hs
    rcases lt_or_eq_of_le (show i ≤ a from hi) with h|rfl
    · obtain ⟨n, hn⟩ := hc i h
      obtain ⟨h1,h2⟩ := H.valid _ (ho n).1 i hn hs
      rw [← (uz n).2 i hn]
      refine ⟨h1, fun j hj sj => ?_⟩
      rw [← (uz n).2 j (hj.le.trans hn)]
      exact h2 j hj sj
    · rw [za]
      exact ⟨(da hs).1, fun j hj sj => (fr j hj sj).1⟩
  · intro b hb
    obtain ⟨n, hn⟩ := hc b hb
    rcases lt_or_eq_of_le hn with h|h
    · obtain ⟨y, hy, ey, ly⟩ := H.down _ (ho n).1 _ h
      exact ⟨y, hy, ey, ly.trans (uz n)⟩
    exact ⟨_, (ho n).1, h.symm, uz n⟩
  · intro i hi hs
    rcases lt_or_eq_of_le (show i ≤ a from hi) with h|rfl
    · exact (fr i h hs).2
    rw [za]
    exact (da hs).2
  · intro ha he n
    refine ⟨_, (ho (n+1)).1, uz _, hp ?_ n⟩
    intro y hy i hi hs
    have h := ((H.valid y hy i hi hs).1.trans_le hi).trans (H.low y hy)
    simp [he, de ha, h.ne]

theorem make_stage (L : Levels) (D : W → Guess)
    (lim : ∀ i ∈ S, IsLimitPointOf Set.univ i)
    (h : ∀ b < a, Stage S b (prev L b) (D b) (L b)) :
    ∃ row, Stage S a (prev L a) (D a) row := by
  classical
  have H := past_of h
  by_cases ha : ∃ b, b < a
  · obtain ⟨b, hb⟩ := ha
    have := small a
    let vals (G : Finset (Set.Iio a)) := G.image (fun i => i.val)
    let seed (p : Set.Iio a × ℕ × Finset (Set.Iio a)) := L p.1.val p.2.1
    let Q := {p : Set.Iio a × ℕ × Finset (Set.Iio a) // Free S (vals p.2.2) (seed p)}
    let q0 : Q := ⟨(⟨b,hb⟩,0,∅), by simp [Free, vals]⟩
    have : Nonempty Q := ⟨q0⟩
    obtain ⟨e, he⟩ := exists_surjective_nat Q
    have old (q : Q) : Old (prev L a) (seed q.val) := by
      have eq : (seed q.val).ht = q.val.1.val := ((h _ q.val.1.property).ok _).1
      refine ⟨q.val.2.1, eq.trans_lt q.val.1.property, ?_⟩
      rw [eq]
    choose z hz using fun q : Q => extend H (old q) q.property (D a) lim
    refine ⟨fun n => z (e n), fun n => (hz (e n)).1, ?_, ?_⟩
    · rintro x ⟨i, hx, ex⟩ F hf
      let G := F.preimage (fun j : Set.Iio a => j.val) Subtype.val_injective.injOn
      have eq : seed (⟨x.ht,hx⟩, i, G) = x := ex
      have fr : Free S (vals G) (seed (⟨x.ht,hx⟩, i, G)) := by
        rw [eq]
        intro j hj sj hmem
        obtain ⟨k, hk, ek⟩ := Finset.mem_image.mp hmem
        exact hf j hj sj (ek ▸ Finset.mem_preimage.mp hk)
      let q : Q := ⟨(⟨x.ht,hx⟩, i, G), fr⟩
      obtain ⟨n, hn⟩ := he q
      refine ⟨n, ?_⟩
      rw [hn]
      refine ⟨eq ▸ (hz q).2.1, ?_⟩
      intro j hj sj hjF
      have lt : (z q).f j < a :=
        (((hz q).1.2.1 j hj sj).1.trans_le hj).trans_eq (hz q).1.1
      apply (hz q).2.2.1 j hj sj
      exact Finset.mem_image.mpr ⟨⟨_,lt⟩, (Finset.mem_preimage (hf := Subtype.val_injective.injOn)).mpr hjF, rfl⟩
    · intro ns _
      obtain ⟨n, hn⟩ := he q0
      refine ⟨n, ?_⟩
      rw [hn]
      exact (hz q0).2.2.2 ns (by simp [q0, vals])
  · let z : Node := ⟨a, id, fun _ _ => rfl⟩
    refine ⟨fun _ => z, fun _ => ⟨rfl, ?_, ?_⟩, ?_, fun _ e => (ha e).elim⟩
    · intro i hi hs
      obtain ⟨b, hb⟩ := (lim i hs).1
      exact (ha ⟨b,hb.trans_le hi⟩).elim
    · exact fun b hb => (ha ⟨b,hb⟩).elim
    · exact fun x hx => (ha ⟨_, H.low x hx⟩).elim

def Built (S : Set W) (D : W → Guess) (L : Levels) :=
  ∀ a, Stage S a (prev L a) (D a) (L a)

theorem build (D : W → Guess) (lim : ∀ i ∈ S, IsLimitPointOf Set.univ i) :
    ∃ L, Built S D L := by
  classical
  let base (a : W) : ℕ → Node := fun _ => ⟨a, id, fun _ _ => rfl⟩
  let fill (a : W) (g : ∀ b : W, b < a → ℕ → Node) : Levels :=
    fun b => if h : b < a then g b h else base b
  let row (a : W) (R : RelN) :=
    if h : ∃ r, Stage S a R (D a) r then h.choose else base a
  let step (a : W) (g : ∀ b : W, b < a → ℕ → Node) := row a (prev (fill a g) a)
  let L : Levels := wellFounded_lt.fix (C := fun _ : W => ℕ → Node) step
  refine ⟨L, fun a => ?_⟩
  refine wellFounded_lt.induction (C := fun a : W => Stage S a (prev L a) (D a) (L a)) a ?_
  · intro a ih
    have eq : prev (fill a (fun b _ => L b)) a = prev L a := by
      funext i x
      by_cases h : x.ht < a <;> simp [prev, h, fill]
    have e : L a = row a (prev L a) := by
      exact (wellFounded_lt.fix_eq (C := fun _ : W => ℕ → Node) step a).trans
        (congrArg (row a) eq)
    have ex := make_stage L D lim ih
    rw [e]
    dsimp only [row]
    rw [dif_pos ex]
    exact ex.choose_spec

abbrev Tr (L : Levels) := {x : Node // ∃ i, L x.ht i = x}
variable {L : Levels} {D : W → Guess}

def ht (t : Tr L) := t.val.ht

def atRow (H : Built S D L) (a : W) (i : ℕ) : Tr L :=
  ⟨L a i, i, by rw [((H a).ok i).1]⟩

theorem ready (H : Built S D L) (t : Tr L) : Ready S (ht t) (prev L (ht t)) t.val := by
  obtain ⟨i, hi⟩ := t.property
  have h := (H (ht t)).ok i
  rw [show L (ht t) i = t.val from hi] at h
  exact h

theorem below (H : Built S D L) (t : Tr L) (b : W) (hb : b < ht t) :
    ∃ u : Tr L, ht u = b ∧ u < t := by
  obtain ⟨x, ⟨i, hx, ex⟩, e, le⟩ := (ready H t).2.2 b hb
  exact ⟨⟨x, i, ex⟩, e, show x < t.val from lt_of_le_not_ge le (fun h => hx.not_ge h.1)⟩

theorem iso (H : Built S D L) (t : Tr L) :
    Nonempty (Set.Iio t ≃o Set.Iio (ht t)) := by
  let f : Set.Iio t → Set.Iio (ht t) := fun x =>
    ⟨ht x.val, height_lt (show x.val.val < t.val from x.property)⟩
  have rel (x y : Set.Iio t) : f x ≤ f y ↔ x ≤ y :=
    ⟨under (show x.val.val ≤ t.val from le_of_lt x.property)
      (show y.val.val ≤ t.val from le_of_lt y.property),
      fun h => (show x.val.val ≤ y.val.val from h).1⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      exact le_antisymm ((rel x y).mp e.le) ((rel y x).mp e.ge)
    · intro b
      obtain ⟨u, e, h⟩ := below H t b b.property
      exact ⟨⟨u,h⟩, Subtype.ext e⟩
  exact ⟨⟨Equiv.ofBijective f bij, fun {x y} => rel x y⟩⟩

theorem thin (H : Built S D L) (a : W) : {t : Tr L | ht t = a}.Countable := by
  apply (Set.countable_range (atRow H a)).mono
  intro t h
  obtain ⟨i, hi⟩ := t.property
  change ht t = a at h
  subst a
  exact Set.mem_range.mpr ⟨i, Subtype.ext hi⟩

theorem short (H : Built S D L) (hs : StationaryInOmegaOne S)
    (C : Set (Tr L)) (hc : IsChain (· ≤ ·) C) : C.Countable := by
  classical
  by_cases h : ∃ a : W, ∀ t ∈ C, ht t < a
  · obtain ⟨a, ha⟩ := h
    have := small a
    apply (Set.countable_iUnion (fun b : Set.Iio a => thin H b.val)).mono
    exact fun t htC => Set.mem_iUnion.mpr ⟨⟨ht t, ha t htC⟩, rfl⟩
  push Not at h
  choose t tc th using h
  let f (a : W) := (t a).val.f a
  have diff (a b : W) (ha : a ∈ S) (hb : b ∈ S) (ab : a < b) : f a ≠ f b := by
    rcases hc.total (tc a) (tc b) with h|h
    · have le : (t a).val ≤ (t b).val := h
      exact fun e => ((ready H (t b)).2.1 b (th b) hb).2 a ab ha
        ((le.2 a (th a)).symm.trans e)
    · have le : (t b).val ≤ (t a).val := h
      exact fun e => ((ready H (t a)).2.1 b ((th b).trans le.1) hb).2 a ab ha
        (e.trans (le.2 b (th b)))
  have inv (i : W) : ∃ b : W, ∀ a ∈ S, f a = i → a = b := by
    by_cases h : ∃ b ∈ S, f b = i
    · obtain ⟨b, hb, eb⟩ := h
      refine ⟨b, fun a ha ea => ?_⟩
      rcases lt_trichotomy a b with h|h|h
      · exact (diff a b ha hb h (ea.trans eb.symm)).elim
      · exact h
      · exact (diff b a hb ha h (eb.trans ea.symm)).elim
    exact ⟨i, fun a ha ea => (h ⟨a,ha,ea⟩).elim⟩
  choose g hg using inv
  obtain ⟨a, ha, _, cl⟩ := hs _ (closure (fun b _ _ => g b))
  have lt : f a < a := ((ready H (t a)).2.1 a (th a) ha).1
  exact ((cl (f a) lt 0 0).ne (hg (f a) a ha rfl).symm).elim

theorem regressive (H : Built S D L) : NonstationaryFor (@ht L) S := by
  let U := (@ht L) ⁻¹' S
  choose f hf using fun t : U => below H t.val (t.val.val.f (ht t.val))
    (((ready H t.val).2.1 _ le_rfl t.property).1)
  refine ⟨f, fun t _ => (hf t).2, ?_⟩
  intro u
  let B := Subtype.val '' (f ⁻¹' {u})
  refine ⟨fun _ => B, fun _ => ?_, (Set.iUnion_const B).symm⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ne le
  have lt : x.val.val.ht < y.val.val.ht := height_lt
    (show x.val.val < y.val.val from lt_of_le_of_ne le (fun e => ne (Subtype.ext e)))
  have ex : f x = u := hx
  have ey : f y = u := hy
  apply ((ready H y.val).2.1 _ le_rfl y.property).2 _ lt x.property
  have h : x.val.val ≤ y.val.val := le
  exact (h.2 _ le_rfl).symm.trans
    ((hf x).1.symm.trans ((congrArg ht (ex.trans ey.symm)).trans (hf y).1))

def decode (c : (W × ℕ × ℕ) ↪ W) (A : W → Set W) (a : W) : Guess :=
  fun b i n => c (b,i,n) ∈ A a

theorem nonspecial (c : (W × ℕ × ℕ) ↪ W) (A : W → Set W)
    (diamond : ∀ X : Set W, StationaryInOmegaOne {a | a ∈ Sᶜ ∧ A a = X ∩ Set.Iio a})
    (H : Built S (decode c A) L) : ¬ IsSpecial (Set.univ : Set (Tr L)) := by
  classical
  rintro ⟨B, anti, cover⟩
  let X := c '' {p : W × ℕ × ℕ | atRow H p.1 p.2.1 ∈ B p.2.2}
  let Q (b : W) (i n : ℕ) (d : W) (j : ℕ) :=
    L b i ≤ L d j ∧ atRow H d j ∈ B n
  have witnesses (b : W) (i n : ℕ) :
      ∃ d : W, (∃ e j, Q b i n e j) → ∃ j, Q b i n d j := by
    by_cases h : ∃ e j, Q b i n e j
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    exact ⟨b, fun h' => (h h').elim⟩
  choose g hg using witnesses
  obtain ⟨a, ⟨ns, eq⟩, pos, cl⟩ :=
    diamond X _ (closure (fun b i n => max (c (b,i,n)) (g b i n)))
  have guess (b : W) (hb : b < a) (i n : ℕ) :
      decode c A a b i n ↔ atRow H b i ∈ B n := by
    unfold decode
    rw [eq]
    constructor
    · rintro ⟨⟨p,hp,e⟩,_⟩
      obtain rfl := c.injective e
      exact hp
    · exact fun h => ⟨⟨(b,i,n), h, rfl⟩, (max_lt_iff.mp (cl b hb i n)).1⟩
  obtain ⟨k, sealedRow⟩ := (H a).block ns pos
  have mem : atRow H a k ∈ ⋃ n, B n := cover ▸ Set.mem_univ _
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp mem
  obtain ⟨x, ⟨i, hx, ex⟩, le, hit⟩ := sealedRow n
  rcases hit with ⟨j, ⟨_, ej⟩, hj⟩ | avoid
  · have l : atRow H x.ht j ≤ atRow H a k :=
      show L x.ht j ≤ L a k from ej.le.trans le
    have ne : atRow H x.ht j ≠ atRow H a k := by
      intro e
      have h : (L x.ht j).ht = (L a k).ht := congrArg ht e
      rw [ej, ((H a).ok k).1] at h
      exact hx.ne h
    exact anti n ((guess x.ht hx j n).mp hj) hn ne l
  · let d := g x.ht i n
    have hd : d < a := (max_lt_iff.mp (cl x.ht hx i n)).2
    obtain ⟨j, lj, bj⟩ := hg x.ht i n ⟨a, k, ex.le.trans le, hn⟩
    have e : (L d j).ht = d := ((H d).ok j).1
    apply avoid (L d j) (ex.ge.trans lj)
    refine ⟨j, ⟨e.trans_lt hd, by rw [e]⟩, ?_⟩
    rw [e]
    exact (guess d hd j n).mpr bj

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_284838.main := by
  intro S hs lim diamond
  obtain ⟨A, _, hd⟩ := diamond
  obtain ⟨c⟩ := coding
  obtain ⟨L, H⟩ := build (decode c A) lim
  refine ⟨Tr L, inferInstance, ht, ⟨iso H, ?_, thin H, short H hs⟩,
    nonspecial c A hd H, regressive H⟩
  exact fun a => ⟨atRow H a 0, ((H a).ok 0).1⟩
