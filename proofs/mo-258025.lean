import OMAStatements.S_mo_258025
import Mathlib

namespace OMA_Helpers

open FirstOrder Ordinal OMA.S_mo_258025

/-- Variable lifted under a quantifier. -/
def lf {n : ℕ} (s : Fin 3 ⊕ Fin n) : Fin 3 ⊕ Fin (n + 1) := Sum.map id Fin.castSucc s

def memR : setLang.Relations 2 := MemSymb.mem

def me {n : ℕ} (s t : Fin 3 ⊕ Fin n) : setLang.BoundedFormula (Fin 3) n :=
  memR.boundedFormula₂ (Language.Term.var s) (Language.Term.var t)

def eqq {n : ℕ} (s t : Fin 3 ⊕ Fin n) : setLang.BoundedFormula (Fin 3) n :=
  FirstOrder.Language.Term.bdEqual (Language.Term.var s) (Language.Term.var t)

/-- `u = {x}`, `v = {x, y}`, `p = {u, v}`. -/
def th {n : ℕ} (p x y u v : Fin 3 ⊕ Fin n) : setLang.BoundedFormula (Fin 3) n :=
  (((me (Sum.inr (Fin.last n)) (lf p)).iff
      (eqq (Sum.inr (Fin.last n)) (lf u) ⊔ eqq (Sum.inr (Fin.last n)) (lf v))) ⊓
   (((me (Sum.inr (Fin.last n)) (lf u)).iff (eqq (Sum.inr (Fin.last n)) (lf x))) ⊓
    ((me (Sum.inr (Fin.last n)) (lf v)).iff
      (eqq (Sum.inr (Fin.last n)) (lf x) ⊔ eqq (Sum.inr (Fin.last n)) (lf y))))).all

lemma me_iff {X : Set ZFSet.{0}} {n : ℕ} (s t : Fin 3 ⊕ Fin n) (v : Fin 3 → X) (xs : Fin n → X) :
    (me s t).Realize v xs ↔ (Sum.elim v xs s).1 ∈ (Sum.elim v xs t).1 := by
  unfold me
  rw [Language.BoundedFormula.realize_rel₂]
  exact Iff.rfl

lemma eqq_iff {X : Set ZFSet.{0}} {n : ℕ} (s t : Fin 3 ⊕ Fin n) (v : Fin 3 → X) (xs : Fin n → X) :
    (eqq s t).Realize v xs ↔ (Sum.elim v xs s) = (Sum.elim v xs t) := by
  unfold eqq
  rw [Language.BoundedFormula.realize_bdEqual]
  exact Iff.rfl

lemma lf_elim {X : Type 1} {n : ℕ} (s : Fin 3 ⊕ Fin n) (v : Fin 3 → X) (xs : Fin n → X) (z : X) :
    Sum.elim v (Fin.snoc xs z : Fin (n + 1) → X) (lf s) = Sum.elim v xs s := by
  rcases s with s | s <;> simp [lf]

lemma th_iff {X : Set ZFSet.{0}} (hX : TransClass X) {n : ℕ} (p x y u w : Fin 3 ⊕ Fin n)
    (v : Fin 3 → X) (xs : Fin n → X) :
    (th p x y u w).Realize v xs ↔
      (Sum.elim v xs u).1 = {(Sum.elim v xs x).1} ∧
      (Sum.elim v xs w).1 = {(Sum.elim v xs x).1, (Sum.elim v xs y).1} ∧
      (Sum.elim v xs p).1 = ZFSet.pair (Sum.elim v xs x).1 (Sum.elim v xs y).1 := by
  unfold th
  simp only [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_inf,
    Language.BoundedFormula.realize_iff, Language.BoundedFormula.realize_sup, me_iff, eqq_iff,
    lf_elim, Sum.elim_inr, Fin.snoc_last]
  generalize Sum.elim v xs p = P
  generalize Sum.elim v xs x = A
  generalize Sum.elim v xs y = B
  generalize Sum.elim v xs u = U
  generalize Sum.elim v xs w = W
  constructor
  · intro h
    have hU : U.1 = {A.1} := by
      ext z
      rw [ZFSet.mem_singleton]
      constructor
      · intro hz
        exact congrArg Subtype.val ((h ⟨z, hX _ U.2 _ hz⟩).2.1.1 hz)
      · rintro rfl
        exact (h A).2.1.2 rfl
    have hW : W.1 = {A.1, B.1} := by
      ext z
      rw [ZFSet.mem_pair]
      constructor
      · intro hz
        exact ((h ⟨z, hX _ W.2 _ hz⟩).2.2.1 hz).imp (congrArg Subtype.val) (congrArg Subtype.val)
      · rintro (rfl | rfl)
        · exact (h A).2.2.2 (Or.inl rfl)
        · exact (h B).2.2.2 (Or.inr rfl)
    refine ⟨hU, hW, ?_⟩
    rw [ZFSet.pair, ← hU, ← hW]
    ext z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      exact ((h ⟨z, hX _ P.2 _ hz⟩).1.1 hz).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact (h U).1.2 (Or.inl rfl)
      · exact (h W).1.2 (Or.inr rfl)
  · rintro ⟨hU, hW, hP⟩ z
    rw [ZFSet.pair, ← hU, ← hW] at hP
    refine ⟨?_, ?_, ?_⟩
    · rw [hP, ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]
    · rw [hU, ZFSet.mem_singleton, Subtype.ext_iff]
    · rw [hW, ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]

lemma parts {X : Set ZFSet.{0}} (hX : TransClass X) {x y : ZFSet.{0}} (h : ZFSet.pair x y ∈ X) :
    ({x} : ZFSet) ∈ X ∧ ({x, y} : ZFSet) ∈ X ∧ x ∈ X ∧ y ∈ X := by
  have h1 : ({x} : ZFSet) ∈ X := hX _ h _ (by simp [ZFSet.pair])
  have h2 : ({x, y} : ZFSet) ∈ X := hX _ h _ (by simp [ZFSet.pair])
  exact ⟨h1, h2, hX _ h2 _ (by simp), hX _ h2 _ (by simp)⟩

def pairF : setLang.Formula (Fin 3) :=
  (th (n := 2) (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inr 0) (Sum.inr 1)).ex.ex

lemma pairF_iff {X : Set ZFSet.{0}} (hX : TransClass X) (v : Fin 3 → X) :
    pairF.Realize v ↔ (v 0).1 = ZFSet.pair (v 1).1 (v 2).1 := by
  unfold pairF Language.Formula.Realize
  simp only [Language.BoundedFormula.realize_ex, th_iff hX, Sum.elim_inl]
  constructor
  · rintro ⟨a, b, -, -, h⟩
    exact h
  · intro h
    obtain ⟨h1, h2, -, -⟩ := parts hX (h ▸ (v 0).2)
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩, rfl, rfl, h⟩

/-- `f` is single valued. Variables: `p q x y z u w u' w'`. -/
def funF : setLang.Formula (Fin 3) :=
  ((me (n := 9) (Sum.inr 0) (Sum.inl 0)).imp ((me (Sum.inr 1) (Sum.inl 0)).imp
    ((th (Sum.inr 0) (Sum.inr 2) (Sum.inr 3) (Sum.inr 5) (Sum.inr 6)).imp
      ((th (Sum.inr 1) (Sum.inr 2) (Sum.inr 4) (Sum.inr 7) (Sum.inr 8)).imp
        (eqq (Sum.inr 3) (Sum.inr 4)))))).alls

lemma funF_iff {X : Set ZFSet.{0}} (hX : TransClass X) (v : Fin 3 → X) :
    funF.Realize v ↔ ∀ x y z, ZFSet.pair x y ∈ (v 0).1 → ZFSet.pair x z ∈ (v 0).1 → y = z := by
  unfold funF
  rw [Language.BoundedFormula.realize_alls]
  simp only [Language.BoundedFormula.realize_imp, th_iff hX, me_iff, eqq_iff, Sum.elim_inl,
    Sum.elim_inr]
  constructor
  · intro h x y z hy hz
    have hy' := hX _ (v 0).2 _ hy
    have hz' := hX _ (v 0).2 _ hz
    obtain ⟨a1, a2, a3, a4⟩ := parts hX hy'
    obtain ⟨b1, b2, b3, b4⟩ := parts hX hz'
    exact congrArg Subtype.val (h ![⟨_, hy'⟩, ⟨_, hz'⟩, ⟨_, a3⟩, ⟨_, a4⟩, ⟨_, b4⟩, ⟨_, a1⟩, ⟨_, a2⟩,
      ⟨_, b1⟩, ⟨_, b2⟩] hy hz ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
  · rintro h xs hp hq ⟨-, -, h1⟩ ⟨-, -, h2⟩
    rw [h1] at hp
    rw [h2] at hq
    exact Subtype.ext (h _ _ _ hp hq)

lemma rk (a b : Ordinal.{0}) : (ZFSet.pair a.toZFSet b.toZFSet).rank <
    Order.succ (Order.succ (Order.succ (max a b))) := by
  simp [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, rank_toZFSet]

lemma j_mem {N M : Set ZFSet.{0}} (j : N ↪ₑ[setLang] M) (a b : N) :
    (j a).1 ∈ (j b).1 ↔ a.1 ∈ b.1 := by
  have h := j.map_formula (me (n := 0) (Sum.inl 0) (Sum.inl 1)) ![a, b, b]
  unfold Language.Formula.Realize at h
  rw [me_iff, me_iff] at h
  exact h

lemma j_pair {N M : Set ZFSet.{0}} (hN : TransClass N) (hM : TransClass M)
    (j : N ↪ₑ[setLang] M) (p a b : N) (h : p.1 = ZFSet.pair a.1 b.1) :
    (j p).1 = ZFSet.pair (j a).1 (j b).1 := by
  have h' := j.map_formula pairF ![p, a, b]
  rw [pairF_iff hN, pairF_iff hM] at h'
  exact h'.2 h

lemma j_fun {N M : Set ZFSet.{0}} (hN : TransClass N) (hM : TransClass M)
    (j : N ↪ₑ[setLang] M) (f : N)
    (h : ∀ x y z, ZFSet.pair x y ∈ f.1 → ZFSet.pair x z ∈ f.1 → y = z) :
    ∀ x y z, ZFSet.pair x y ∈ (j f).1 → ZFSet.pair x z ∈ (j f).1 → y = z := by
  have h' := j.map_formula funF ![f, f, f]
  rw [funF_iff hN, funF_iff hM] at h'
  exact h'.2 h

lemma isFun_sv {N : Set ZFSet.{0}} {d : Ordinal.{0}} {f : N} (hf : IsFun N d f) :
    ∀ x y z, ZFSet.pair x y ∈ f.1 → ZFSet.pair x z ∈ f.1 → y = z := by
  intro x y z hy hz
  obtain ⟨a, ha, b, hb, h1⟩ := hf.1 _ hy
  obtain ⟨a', ha', c, hc, h2⟩ := hf.1 _ hz
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h1
  obtain ⟨h3, rfl⟩ := ZFSet.pair_inj.1 h2
  rw [(hf.2 a ha).unique hy hz]

lemma lt3 {d a b : Ordinal.{0}} (hd : Order.IsSuccLimit d) (ha : a < d) (hb : b < d) :
    Order.succ (Order.succ (Order.succ (max a b))) < d :=
  hd.succ_lt (hd.succ_lt (hd.succ_lt (max_lt ha hb)))

lemma le3 (m : Ordinal.{0}) : m < Order.succ (Order.succ (Order.succ m)) :=
  (Order.lt_succ m).trans ((Order.lt_succ _).trans (Order.lt_succ _))

lemma key {N : Set ZFSet.{0}} (hN : TransClass N) (K : EmbClass N) {d : Ordinal.{0}}
    (hd : Order.IsSuccLimit d) (f : N) (hf : IsFun N d f) (k : Ordinal.{0}) (hk : k < d)
    (hs : StrongFor N K d f k) : Witness N K f k := by
  have sv := isFun_sv hf
  constructor
  · intro a hak c hac
    by_contra hck
    rw [not_lt] at hck
    have hcd : c < d := by
      obtain ⟨a', -, b, hb, h1⟩ := hf.1 _ hac
      have h2 := congrArg ZFSet.rank (ZFSet.pair_inj.1 h1).2
      rw [rank_toZFSet, rank_toZFSet] at h2
      exact h2 ▸ hb
    obtain ⟨M, j, -, hM, hcr, ⟨hkN, hjk⟩, hA, -⟩ := hs _ (lt3 hd (hak.trans hk) hcd)
    have hpN := hN _ f.2 _ hac
    obtain ⟨-, -, haN, hcN⟩ := parts hN hpN
    have h1 := j_pair hN hM j ⟨_, hpN⟩ ⟨_, haN⟩ ⟨_, hcN⟩ rfl
    have h2 := (j_mem j ⟨_, hpN⟩ f).2 hac
    rw [h1, hcr.2 a hak haN] at h2
    have hjc := j_fun hN hM j f sv _ _ _ h2 ((hA _ (rk a c)).2 hac)
    have hcn := (le_max_right a c).trans_lt (le3 (max a c))
    rcases hck.eq_or_lt with rfl | hlt
    · rw [hjc] at hjk
      have := ZFSet.rank_lt_of_mem hjk
      rw [rank_toZFSet, rank_toZFSet] at this
      exact lt_asymm this hcn
    · have h3 := (j_mem j ⟨_, hkN⟩ ⟨_, hcN⟩).2 (mem_toZFSet_iff.2 ⟨k, hlt, rfl⟩)
      rw [hjc] at h3
      have := (ZFSet.rank_lt_of_mem hjk).trans (ZFSet.rank_lt_of_mem h3)
      rw [rank_toZFSet, rank_toZFSet] at this
      exact lt_asymm this hcn
  · obtain ⟨b, hb, -⟩ := hf.2 k hk
    have hbd : b < d := by
      obtain ⟨a', -, b', hb', h1⟩ := hf.1 _ hb
      have h2 := congrArg ZFSet.rank (ZFSet.pair_inj.1 h1).2
      rw [rank_toZFSet, rank_toZFSet] at h2
      exact h2 ▸ hb'
    obtain ⟨M, j, hK, hM, hcr, -, hA, hV⟩ := hs _ (lt3 hd hk hbd)
    have hj := (hA _ (rk k b)).2 hb
    refine ⟨M, j, hK, hM, hcr, b, fun y => ⟨fun hy => j_fun hN hM j f sv _ _ _ hy hj, ?_⟩, ?_⟩
    · rintro rfl
      exact hj
    · intro x hx hxb
      exact hV x hx (hxb.trans ((le_max_right k b).trans_lt (le3 (max k b))))

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_258025.main := by
  intro N hN K d hd
  refine ⟨fun f hf k hk hs => OMA_Helpers.key hN K hd f hf k hk hs, fun hW f hf => ?_⟩
  obtain ⟨k, hk, hs⟩ := hW f (by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hf.1 x hx
    exact (OMA_Helpers.rk a b).trans (OMA_Helpers.lt3 hd ha hb))
  exact ⟨k, hk, OMA_Helpers.key hN K hd f hf k hk hs⟩
