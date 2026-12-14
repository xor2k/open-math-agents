import OMAStatements.S_mo_472338
import Mathlib.Data.List.Induction
import Mathlib.Logic.Function.Basic

open OMA.S_mo_472338

namespace CohenTower

variable {P : ForcingPoset} {T : FSForcingTower P} {p q : P.Carrier}

lemma down {n : Nat} {b : Bool} (h : P.le q p) (hb : ForcesBit T p n b) :
    ForcesBit T q n b := by
  cases b
  · exact T.down0 h hb
  · exact T.down1 h hb

lemma snoc (s : List Bool) (b : Bool) :
    ForcesSeq T p (s ++ [b]) ↔ ForcesSeq T p s ∧ ForcesBit T p s.length b := by
  simp only [ForcesSeq, List.get_eq_getElem]
  constructor
  · intro h
    constructor
    · intro i hi
      have e := h i (by simp; omega)
      rw [List.getElem_append_left hi] at e
      exact e
    · have e := h s.length (by simp)
      rw [List.getElem_append_right (Nat.le_refl _)] at e
      simpa using e
  · rintro ⟨h, hb⟩ i hi
    by_cases lt : i < s.length
    · rw [List.getElem_append_left lt]
      exact h i lt
    · simp only [List.length_append, List.length_cons, List.length_nil] at hi
      have eq : i = s.length := by omega
      subst i
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa using hb

lemma initial {k : Nat} (hp : T.inStage k p) (n : Nat) (hn : n ≤ k) :
    ∃ q, P.le q p ∧ T.inStage k q ∧ ∃ s : List Bool, s.length = n ∧ ForcesSeq T q s := by
  induction n with
  | zero => exact ⟨p, P.le_refl p, hp, [], rfl, fun i hi => by simp at hi⟩
  | succ n ih =>
    obtain ⟨q, hq, st, s, len, hs⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨r, hr, sr, d⟩ := T.decide_in_stage (show n < k from hn) st
    have bit : ∃ b, ForcesBit T r n b := by
      cases d with
      | inl h => exact ⟨false, h⟩
      | inr h => exact ⟨true, h⟩
    obtain ⟨b, hb⟩ := bit
    refine ⟨r, P.le_trans hr hq, sr, s ++ [b], by simp [len], (snoc s b).2 ?_⟩
    exact ⟨fun i hi => down hr (hs i hi), len.symm ▸ hb⟩

lemma splitBit {n : Nat} (hp : T.inStage n p) (b : Bool) :
    ∃ q, P.le q p ∧ T.inStage (n+1) q ∧ ForcesBit T q n b := by
  cases b
  · exact T.split0 hp
  · exact T.split1 hp

lemma extend {s : List Bool} (hp : T.inStage s.length p) (hs : ForcesSeq T p s)
    (u : List Bool) : ∃ q, P.le q p ∧ ForcesSeq T q (s ++ u) := by
  induction u generalizing p s with
  | nil => exact ⟨p, P.le_refl p, by simpa using hs⟩
  | cons b u ih =>
    obtain ⟨q, hq, st, hb⟩ := splitBit hp b
    have h : ForcesSeq T q (s ++ [b]) :=
      (snoc s b).2 ⟨fun i hi => down hq (hs i hi), hb⟩
    obtain ⟨r, hr, e⟩ := ih (by simpa using st) h
    exact ⟨r, P.le_trans hr hq, by simpa using e⟩

lemma agree {G : P.Carrier → Prop} (hg : IsFilter P G) {n : Nat} {a b : Bool}
    (ha : ∃ p, G p ∧ ForcesBit T p n a) (hb : ∃ p, G p ∧ ForcesBit T p n b) :
    a = b := by
  obtain ⟨p, gp, ap⟩ := ha
  obtain ⟨q, gq, bq⟩ := hb
  obtain ⟨r, _, rp, rq⟩ := hg.directed gp gq
  have ar := down rp ap
  have br := down rq bq
  cases a <;> cases b
  · rfl
  · exact (T.disjoint n r ⟨ar, br⟩).elim
  · exact (T.disjoint n r ⟨br, ar⟩).elim
  · rfl

lemma segment {G : P.Carrier → Prop} (hg : IsFilter P G) {c : Nat → Bool}
    (hc : ∀ n, ∃ q, G q ∧ ForcesBit T q n (c n)) (gp : G p)
    (s : List Bool) (hs : ForcesSeq T p s) : initSeg c s.length = s := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s b ih =>
    obtain ⟨h, hb⟩ := (snoc s b).1 hs
    have e : c s.length = b := agree hg (hc _) ⟨p, gp, hb⟩
    simp [initSeg, ih h, e]

abbrev ProdCond (Q : Nat → NontrivialForcingPoset) :=
  FSProdElem (fun n => (Q n).toForcingPoset)

variable (Q : Nat → NontrivialForcingPoset)

def stage (k : Nat) (p : ProdCond Q) : Prop :=
  ∀ i, k ≤ i → p.val i = (Q i).top

lemma replaceAt {n k : Nat} {p : ProdCond Q} (lt : n < k) (hp : stage Q k p)
    (v : (Q n).Carrier) (hv : (Q n).le v (p.val n)) :
    ∃ q : ProdCond Q, (∀ i, (Q i).le (q.val i) (p.val i)) ∧ stage Q k q ∧ q.val n = v := by
  let f := Function.update p.val n v
  have st : ∀ i, k ≤ i → f i = (Q i).top := by
    intro i hi
    unfold f
    rw [Function.update_of_ne (show i ≠ n by omega), hp i hi]
  refine ⟨⟨f, k, st⟩, ?_, st, Function.update_self _ _ _⟩
  intro i
  change (Q i).le (f i) (p.val i)
  unfold f
  by_cases e : i = n
  · subst i
    rw [Function.update_self]
    exact hv
  · rw [Function.update_of_ne e]
    exact (Q i).le_refl _

lemma fresh {n : Nat} {p : ProdCond Q} (hp : stage Q n p) (v : (Q n).Carrier) :
    ∃ q : ProdCond Q, (∀ i, (Q i).le (q.val i) (p.val i)) ∧
      stage Q (n+1) q ∧ q.val n = v := by
  apply replaceAt Q (Nat.lt_succ_self n) (fun i hi => hp i (Nat.le_of_succ_le hi))
  rw [hp n (Nat.le_refl n)]
  exact (Q n).le_top _

def productTower : FSForcingTower (fsProdPoset (fun n => (Q n).toForcingPoset)) where
  inStage := stage Q
  inStage_mono h hp i hi := hp i (Nat.le_trans h hi)
  finite_support p := p.supp_bound
  F0 n p := (Q n).le (p.val n) (Q n).witness0
  F1 n p := Incompat (Q n).toForcingPoset (p.val n) (Q n).witness0
  disjoint n p h := h.2 ⟨p.val n, (Q n).le_refl _, h.1⟩
  down0 {n p q} h hp := (Q n).le_trans (h n) hp
  down1 {n p q} h hp := by
    rintro ⟨r, hr, hw⟩
    exact hp ⟨r, (Q n).le_trans hr (h n), hw⟩
  decide_in_stage {n k p} lt hp := by
    by_cases h : Compat (Q n).toForcingPoset (p.val n) (Q n).witness0
    · obtain ⟨v, hv, hw⟩ := h
      obtain ⟨q, hq, st, e⟩ := replaceAt Q lt hp v hv
      exact ⟨q, hq, st, Or.inl (by rw [e]; exact hw)⟩
    · exact ⟨p, fun i => (Q i).le_refl _, hp, Or.inr h⟩
  split0 {n p} hp := by
    obtain ⟨q, hq, st, e⟩ := fresh Q hp (Q n).witness0
    exact ⟨q, hq, st, by rw [e]; exact (Q n).le_refl _⟩
  split1 {n p} hp := by
    obtain ⟨q, hq, st, e⟩ := fresh Q hp (Q n).witness1
    refine ⟨q, hq, st, ?_⟩
    rw [e]
    rintro ⟨r, hr, hw⟩
    exact (Q n).incompat_witnesses ⟨r, hw, hr⟩

lemma strict (S : IndexedFSSystem) {n k : Nat} (h : n < k) :
    S.lt (S.cofinal n) (S.cofinal k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : n = k
    · subst k
      exact S.cofinal_strict n
    · exact S.lt_trans (ih (by omega)) (S.cofinal_strict k)

def restrictTower (S : IndexedFSSystem) : FSForcingTower S.poset where
  inStage n := S.stage (S.cofinal n)
  inStage_mono {m n p} h hp := by
    by_cases e : m = n
    · subst n
      exact hp
    · exact S.stage_mono (strict S (show m < n by omega)) hp
  finite_support p := by
    obtain ⟨i, hi⟩ := S.finite_support p
    obtain ⟨n, hn⟩ := S.cofinal_unbounded i
    exact ⟨n, S.stage_mono hn hi⟩
  F0 := S.stepF0
  F1 := S.stepF1
  disjoint := S.step_disjoint
  down0 := S.step_down0
  down1 := S.step_down1
  decide_in_stage h hp := S.step_decide (strict S h) hp
  split0 := S.step_split0
  split1 := S.step_split1

end CohenTower

open CohenTower

theorem OMA.solution : type_of% @OMA.S_mo_472338.main := by
  refine ⟨?_, fun Q => ⟨productTower Q, fun _ _ => Iff.rfl⟩,
    fun S => ⟨restrictTower S, rfl, rfl⟩⟩
  intro P T
  refine ⟨?_, ?_, ?_⟩
  · intro D hd p
    obtain ⟨k, hp⟩ := T.finite_support p
    obtain ⟨q, hq, st, s, len, hs⟩ := initial hp k (Nat.le_refl k)
    obtain ⟨t, ⟨u, rfl⟩, ht⟩ := hd s
    obtain ⟨r, hr, h⟩ := extend (by rw [len]; exact st) hs u
    exact ⟨r, P.le_trans hr hq, s ++ u, ht, h⟩
  · intro x p
    obtain ⟨n, hp⟩ := T.finite_support p
    obtain ⟨q, hq, _, hb⟩ := splitBit hp (!x n)
    exact ⟨q, hq, n, hb⟩
  · intro G Ds hg hd hm
    have bits : ∀ n, ∃ b, ∃ p, G p ∧ ForcesBit T p n b := by
      intro n
      obtain ⟨p, gp, h | h⟩ := hd n
      · exact ⟨false, p, gp, h⟩
      · exact ⟨true, p, gp, h⟩
    obtain ⟨c, hc⟩ := Classical.axiomOfChoice bits
    refine ⟨c, hc, fun d hd => funext (fun n => agree hg (hd n) (hc n)), ?_⟩
    intro D hD
    obtain ⟨p, gp, s, ds, hs⟩ := hm D hD
    exact ⟨s.length, by rw [segment hg hc gp s hs]; exact ds⟩
