import OMAStatements.S_mo_406294

open OMA.S_mo_406294

namespace Omniscience

private lemma true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b with
  | false => exact False.elim (h rfl)
  | true => rfl

private def evens (f : BinSeq) : BinSeq := fun k => f (2 * k)

private lemma odd_true {f : BinSeq} (hf : AtMostOneFalse f)
    (h : ∃ n, evens f n = false) : ∀ k, f (2 * k + 1) = true := by
  obtain ⟨n, hn⟩ := h
  intro k
  apply true_of_ne_false
  intro hk
  have heq := hf (2 * n) (2 * k + 1) hn hk
  omega

private lemma fromE (E : BinSeq → Bool) (hE : IsEFunctional E) : LPO := by
  intro f
  cases h : E f with
  | false => exact Or.inl ((hE f).1.mp h)
  | true => exact Or.inr ((hE f).2.mp h)

private lemma weaker (h : LPO) : WLPO ∧ LLPO := by
  constructor
  · intro f
    rcases h f with ⟨n, hn⟩ | hall
    · exact Or.inr fun ht => Bool.false_ne_true (hn.symm.trans (ht n))
    · exact Or.inl hall
  · intro f hf
    rcases h (evens f) with hex | hall
    · exact Or.inr (odd_true hf hex)
    · exact Or.inl hall

private lemma postprocess {f : BinSeq} (hf : AtMostOneFalse f) (b : Bool)
    (hb : lpoProb.spec (evens f) b) : llpoProb.spec f (!b) := by
  cases b with
  | false => exact ⟨(fun h => by cases h), fun _ => odd_true hf (hb.1.mp rfl)⟩
  | true => exact ⟨fun _ => hb.2.mp rfl, (fun h => by cases h)⟩

private lemma llpoE (E : BinSeq → Bool) (hE : IsEFunctional E) :
    IsLLPOFunctional (fun f => !(E (evens f))) :=
  fun f hf => postprocess hf _ (hE (evens f))

private lemma realizers (E : BinSeq → Bool) (hE : IsEFunctional E) :
    IsWLPOFunctional E ∧ ∃ L, IsLLPOFunctional L := by
  refine ⟨fun f => ⟨(hE f).2, ?_⟩, ⟨_, llpoE E hE⟩⟩
  rw [← (hE f).2]
  exact Bool.eq_false_iff

private def ones : BinSeq := fun _ => true

private def spike (n : Nat) : BinSeq := fun i => if i = n then false else true

private lemma spike_dom (n : Nat) : AtMostOneFalse (spike n) := by
  intro i j hi hj
  simp [spike] at hi hj
  exact hi.trans hj.symm

private lemma stable (t : ContTree Bool) :
    ∃ N : Nat, ∀ n ≥ N, evalCont t (spike n) = evalCont t ones := by
  induction t with
  | ret b => exact ⟨0, fun _ _ => rfl⟩
  | query i k ih =>
    obtain ⟨N, hN⟩ := ih true
    refine ⟨max (i + 1) N, fun n hn => ?_⟩
    have hi : spike n i = true := if_neg (by omega)
    simp only [evalCont, hi]
    exact hN n (by omega)

private def index : Bool → Nat → Nat
  | false, k => 2 * k
  | true, k => 2 * k + 1

private lemma valid (f : BinSeq) (b : Bool) :
    llpoProb.spec f b ↔ ∀ k, f (index b k) = true := by
  cases b <;> simp [llpoProb, index]

private lemma noE : ¬ ∃ t : ContTree Bool, IsEFunctional (evalCont t) := by
  rintro ⟨t, ht⟩
  obtain ⟨N, hN⟩ := stable t
  have h := (ht (spike N)).2.mp ((hN N (Nat.le_refl N)).trans
    ((ht ones).2.mpr (fun _ => rfl))) N
  simp [spike] at h

private lemma noLLPO : ¬ ∃ t : ContTree Bool, IsLLPOFunctional (evalCont t) := by
  rintro ⟨t, ht⟩
  obtain ⟨N, hN⟩ := stable t
  let n := index (evalCont t ones) N
  have hn : N ≤ n := by
    unfold n
    cases evalCont t ones <;> simp only [index] <;> omega
  have h := (valid (spike n) (evalCont t (spike n))).mp (ht _ (spike_dom n))
  rw [hN n hn] at h
  have bad : spike n n = true := h N
  simp [spike] at bad

private def bindCont : ContTree Bool → (Bool → ContTree Bool) → ContTree Bool
  | .ret a, g => g a
  | .query n k, g => .query n (fun b => bindCont (k b) g)

private lemma eval_bind (t : ContTree Bool) (g : Bool → ContTree Bool) (f : BinSeq) :
    evalCont (bindCont t g) f = evalCont (g (evalCont t f)) f := by
  induction t with
  | ret a => rfl
  | query n k ih => exact ih (f n)

private def substCont (H : Nat → ContTree Bool) : ContTree Bool → ContTree Bool
  | .ret y => .ret y
  | .query n k => bindCont (H n) (fun b => substCont H (k b))

private lemma eval_subst (H : Nat → ContTree Bool) (t : ContTree Bool) (f : BinSeq) :
    evalCont (substCont H t) f = evalCont t (fun m => evalCont (H m) f) := by
  induction t with
  | ret y => rfl
  | query n k ih =>
    simp only [substCont, eval_bind, evalCont]
    exact ih (evalCont (H n) f)

private lemma reflexive (P : Type2Prob) : WeihrauchLe P P :=
  ⟨fun m => .query m .ret, .ret, fun _ hf => ⟨hf, fun _ hb => hb⟩⟩

private lemma transitive (P Q R : Type2Prob) :
    WeihrauchLe P Q → WeihrauchLe Q R → WeihrauchLe P R := by
  rintro ⟨H, K, h⟩ ⟨G, L, g⟩
  refine ⟨fun m => substCont H (G m), fun b => bindCont (substCont H (L b)) K,
    fun f hf => ?_⟩
  have hg := g (fun i => evalCont (H i) f) (h f hf).1
  simp only [eval_subst, eval_bind]
  exact ⟨hg.1, fun b hb => (h f hf).2 _ (hg.2 b hb)⟩

private lemma reduction : WeihrauchLe llpoProb lpoProb :=
  ⟨fun m => .query (2 * m) .ret, fun b => .ret (!b),
    fun _ hf => ⟨trivial, postprocess hf⟩⟩

private lemma total (f : BinSeq) (hf : AtMostOneFalse f) :
    ∃ b, llpoProb.spec f b := by
  by_cases h : ∃ k, evens f k = false
  · exact ⟨true, (valid f true).mpr (odd_true hf h)⟩
  · refine ⟨false, (valid f false).mpr (fun k => ?_)⟩
    exact true_of_ne_false fun hk => h ⟨k, hk⟩

private lemma separation : ¬ WeihrauchLe lpoProb llpoProb := by
  rintro ⟨H, K, h⟩
  let F : BinSeq → BinSeq := fun f m => evalCont (H m) f
  have eventuallyInvalid (b : Bool) :
      ∃ N : Nat, ∀ n ≥ N, ¬ llpoProb.spec (F (spike n)) b := by
    by_cases hz : ∃ k, F ones (index b k) = false
    · obtain ⟨k, hk⟩ := hz
      obtain ⟨N, hN⟩ := stable (H (index b k))
      refine ⟨N, fun n hn hs => ?_⟩
      have ht := (valid _ b).mp hs k
      exact Bool.false_ne_true (hk.symm.trans ((hN n hn).symm.trans ht))
    · have hs : llpoProb.spec (F ones) b := (valid _ b).mpr fun k =>
        true_of_ne_false fun hk => hz ⟨k, hk⟩
      have ht : evalCont (K b) ones = true :=
        ((h ones trivial).2 b hs).2.mpr (fun _ => rfl)
      obtain ⟨N, hN⟩ := stable (K b)
      refine ⟨N, fun n hn hb => ?_⟩
      have bad := ((h (spike n) trivial).2 b hb).2.mp ((hN n hn).trans ht) n
      simp [spike] at bad
  obtain ⟨A, hA⟩ := eventuallyInvalid false
  obtain ⟨B, hB⟩ := eventuallyInvalid true
  obtain ⟨b, hb⟩ := total (F (spike (max A B))) (h _ trivial).1
  cases b with
  | false => exact hA _ (Nat.le_max_left A B) hb
  | true => exact hB _ (Nat.le_max_right A B) hb

private def embed : ContTree Bool → OracleTree
  | .ret y => .ret y
  | .query n k => .askInput n (fun b => embed (k b))

private lemma eval_embed (c : ContTree Bool) (Φ : BinSeq → Bool) (f : BinSeq) :
    evalOracle Φ (embed c) f = evalCont c f := by
  induction c with
  | ret y => rfl
  | query n k ih => exact ih (f n)

private def negate : OracleTree → OracleTree
  | .ret y => .ret (!y)
  | .askInput n k => .askInput n (fun b => negate (k b))
  | .askOracle seq k => .askOracle seq (fun b => negate (k b))

private lemma eval_negate (Φ : BinSeq → Bool) (t : OracleTree) (f : BinSeq) :
    evalOracle Φ (negate t) f = !(evalOracle Φ t f) := by
  induction t with
  | ret y => rfl
  | askInput n k ih => exact ih (f n)
  | askOracle seq k _ ih => exact ih (Φ (fun m => evalOracle Φ (seq m) f))

private def compilePred : {k : Nat} → ArithPred k → OracleTree
  | 0, .clopen c => embed c
  | _ + 1, .existsNeg g => .askOracle (fun n => negate (compilePred (g n))) .ret

private lemma eval_compile {k : Nat} (P : ArithPred k) (E : BinSeq → Bool)
    (hE : IsEFunctional E) (f : BinSeq) :
    evalOracle E (compilePred P) f = false ↔ evalArith P f := by
  induction P with
  | clopen c => simp only [compilePred, eval_embed, evalArith]
  | existsNeg g ih =>
    simp only [compilePred, evalOracle, eval_negate, evalArith]
    rw [(hE _).1]
    apply exists_congr
    intro n
    rw [← ih n]
    cases evalOracle E (compilePred (g n)) f <;> simp

end Omniscience

open Omniscience

theorem OMA.solution : type_of% @OMA.S_mo_406294.main := by
  refine ⟨⟨fromE, weaker, realizers, noE, noLLPO⟩,
    ⟨reflexive, transitive, reduction, separation⟩,
    fun _ P => ⟨compilePred P, eval_compile P⟩,
    ⟨fun c => ⟨embed c, eval_embed c⟩, ?_⟩⟩
  exact ⟨.askOracle (fun n => .askInput n .ret) .ret,
    .askOracle (fun k => .askInput (2 * k) .ret) (fun b => .ret (!b)),
    fun E hE => ⟨hE, llpoE E hE⟩⟩
