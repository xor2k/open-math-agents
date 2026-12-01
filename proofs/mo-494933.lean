import OMAStatements.S_mo_494933

/-!
A computable generator for all totally balanced hypergraphs on `n` vertices.
By encoding any vertex embedding `Fin k ↪ Fin n` in base `n + 1`, the existence
of a special cycle is equivalent to a bounded primitive recursive arithmetic
predicate, so filtering `List.range (2 ^ (2 ^ n))` produces every eligible
hypergraph code without duplicates.
-/

open OMA.S_mo_494933

private lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private lemma testBit_eq_true_iff (a i : ℕ) :
    a.testBit i = true ↔ (a / 2 ^ i) % 2 = 1 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.land_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma primrecRel_testBit : PrimrecRel (fun a i : ℕ => a.testBit i = true) := by
  have h : PrimrecPred (fun p : ℕ × ℕ => (p.1 / 2 ^ p.2) % 2 = 1) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp Primrec.fst (primrec_pow.comp (Primrec.const 2) Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1)
  exact h.of_eq fun p => (testBit_eq_true_iff p.1 p.2).symm

private lemma primrecPred_imp {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a => p a → q a :=
  (hp.not.or hq).of_eq fun a => by tauto

private lemma primrecPred_iff {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a => p a ↔ q a :=
  ((hp.and hq).or (hp.not.and hq.not)).of_eq fun a => by tauto

private lemma primrecPred_exists_lt {α : Type*} [Primcodable α] {b : α → ℕ}
    {R : ℕ → α → Prop} (hb : Primrec b) (hR : PrimrecRel R) :
    PrimrecPred fun a => ∃ x < b a, R x a :=
  (hR.exists_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq fun a => by simp

private lemma primrecPred_forall_lt {α : Type*} [Primcodable α] {b : α → ℕ}
    {R : ℕ → α → Prop} (hb : Primrec b) (hR : PrimrecRel R) :
    PrimrecPred fun a => ∀ x < b a, R x a :=
  (hR.forall_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq fun a => by simp

private def digit (B code i : ℕ) : ℕ := (code / B ^ i) % B

private lemma primrec_digit :
    Primrec (fun p : (ℕ × ℕ) × ℕ => digit p.1.1 p.1.2 p.2) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp
      (Primrec.snd.comp Primrec.fst)
      (primrec_pow.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
    (Primrec.fst.comp Primrec.fst)

private lemma base_encode {B k : ℕ} (hB : 0 < B) (d : ℕ → ℕ)
    (hd : ∀ i < k, d i < B) :
    ∃ code < B ^ k, ∀ i < k, digit B code i = d i := by
  induction k generalizing d with
  | zero =>
    exact ⟨0, by simp, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨code', hcode', hdig'⟩ :=
      ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (Nat.succ_lt_succ hi))
    refine ⟨d 0 + B * code', ?_, ?_⟩
    · have h0 : d 0 < B := hd 0 (Nat.zero_lt_succ k)
      have h1 : d 0 + B * code' < B + B * code' := Nat.add_lt_add_right h0 (B * code')
      have h2 : B + B * code' = B * (code' + 1) := by ring
      have h3 : B * (code' + 1) ≤ B * B ^ k := Nat.mul_le_mul_left B hcode'
      rw [Nat.pow_succ']
      exact lt_of_lt_of_le (h2 ▸ h1) h3
    · intro i hi
      cases i with
      | zero =>
        simp [digit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0 (Nat.zero_lt_succ k))]
      | succ i =>
        unfold digit
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hd 0 (Nat.zero_lt_succ k)), Nat.zero_add]
        exact hdig' i (Nat.lt_of_succ_lt_succ hi)

private def EdgeMatches (n k code j e i : ℕ) : Prop :=
  e.testBit (digit (n + 1) code i) = true ↔ i = j ∨ i = (j + 1) % k

private def EdgeAt (n H k code j e : ℕ) : Prop :=
  H.testBit e = true ∧ ∀ i < k, EdgeMatches n k code j e i

private def HasEdgeAt (n H k code j : ℕ) : Prop :=
  ∃ e < 2 ^ n, EdgeAt n H k code j e

private def AllEdges (n H k code : ℕ) : Prop :=
  ∀ j < k, HasEdgeAt n H k code j

private def AllLtN (n k code : ℕ) : Prop :=
  ∀ i < k, digit (n + 1) code i < n

private def AllDistinct (n k code : ℕ) : Prop :=
  ∀ i₁ < k, ∀ i₂ < k, i₁ ≠ i₂ → digit (n + 1) code i₁ ≠ digit (n + 1) code i₂

private def HasCode (n H k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ code < (n + 1) ^ k, AllLtN n k code ∧ AllDistinct n k code ∧ AllEdges n H k code

private def SpecialCycleArith (n H : ℕ) : Prop :=
  ∃ k < n + 1, HasCode n H k

private lemma specialCycle_iff_arith (n H : ℕ) :
    SpecialCycle n H ↔ SpecialCycleArith n H := by
  constructor
  · rintro ⟨k, hk3, v, hv⟩
    have hkn : k ≤ n := by
      simpa using Fintype.card_le_of_injective v v.injective
    refine ⟨k, Nat.lt_succ_of_le hkn, hk3, ?_⟩
    let d : ℕ → ℕ := fun i => if hi : i < k then (v ⟨i, hi⟩).val else 0
    have hd : ∀ i < k, d i < n + 1 := fun i hi => by
      simp only [d, hi, dite_true]
      exact Nat.lt_succ_of_lt (v ⟨i, hi⟩).isLt
    obtain ⟨code, hcode_lt, hdig⟩ := base_encode (Nat.succ_pos n) d hd
    have hdig_val : ∀ i (hi : i < k), digit (n + 1) code i = (v ⟨i, hi⟩).val := by
      intro i hi
      rw [hdig i hi]
      simp [d, hi]
    refine ⟨code, hcode_lt, ?_, ?_, ?_⟩
    · intro i hi
      rw [hdig_val i hi]
      exact (v ⟨i, hi⟩).isLt
    · intro i₁ hi₁ i₂ hi₂ hne heq
      rw [hdig_val i₁ hi₁, hdig_val i₂ hi₂] at heq
      have hinj : (⟨i₁, hi₁⟩ : Fin k) = ⟨i₂, hi₂⟩ := v.injective (Fin.ext heq)
      exact hne (congrArg Fin.val hinj)
    · intro j hj
      obtain ⟨e, he_lt, he_bit, he_match⟩ := hv ⟨j, hj⟩
      refine ⟨e, he_lt, he_bit, fun i hi => ?_⟩
      unfold EdgeMatches
      rw [hdig_val i hi]
      simpa [Fin.ext_iff] using he_match ⟨i, hi⟩
  · rintro ⟨k, _, hk3, code, _, hlt, hdist, hedges⟩
    let v : Fin k ↪ Fin n :=
      { toFun := fun i => ⟨digit (n + 1) code i.val, hlt i.val i.isLt⟩
        inj' := fun i₁ i₂ heq => by
          by_contra hne
          exact hdist i₁.val i₁.isLt i₂.val i₂.isLt (fun hv => hne (Fin.ext hv))
            (congrArg Fin.val heq) }
    refine ⟨k, hk3, v, fun j => ?_⟩
    obtain ⟨e, he_lt, he_bit, he_match⟩ := hedges j.val j.isLt
    refine ⟨e, he_lt, he_bit, fun i => ?_⟩
    have hm := he_match i.val i.isLt
    unfold EdgeMatches at hm
    have hv_val : (v i).val = digit (n + 1) code i.val := rfl
    rw [hv_val, hm, Fin.ext_iff]

private lemma primrec_edgeMatches :
    PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      EdgeMatches p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 p.1) := by
  let i : (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) → ℕ := fun p => p.1
  let n : (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) → ℕ := fun p => p.2.1
  let k : (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) → ℕ := fun p => p.2.2.1
  let code : (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) → ℕ := fun p => p.2.2.2.1
  let j : (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) → ℕ := fun p => p.2.2.2.2.1
  let e : (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) → ℕ := fun p => p.2.2.2.2.2
  have hi : Primrec i := Primrec.fst
  have hn : Primrec n := Primrec.fst.comp Primrec.snd
  have hk : Primrec k := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hcode : Primrec code :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hj : Primrec j :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have he : Primrec e :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hdig : Primrec (fun p => digit (n p + 1) (code p) (i p)) :=
    primrec_digit.comp
      ((Primrec.pair (Primrec.nat_add.comp hn (Primrec.const 1)) hcode).pair hi)
  have hlhs : PrimrecPred (fun p => (e p).testBit (digit (n p + 1) (code p) (i p)) = true) :=
    primrecRel_testBit.comp he hdig
  have hrhs1 : PrimrecPred (fun p => i p = j p) := Primrec.eq.comp hi hj
  have hrhs2 : PrimrecPred (fun p => i p = (j p + 1) % k p) :=
    Primrec.eq.comp hi (Primrec.nat_mod.comp (Primrec.nat_add.comp hj (Primrec.const 1)) hk)
  exact primrecPred_iff hlhs (hrhs1.or hrhs2)

private lemma primrec_edgeAt :
    PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      EdgeAt p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 p.1) := by
  let e : (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) → ℕ := fun p => p.1
  let H : (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) → ℕ := fun p => p.2.2.1
  let k : (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) → ℕ := fun p => p.2.2.2.1
  have he : Primrec e := Primrec.fst
  have hH : Primrec H := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec k :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h1 : PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) => (H p).testBit (e p) = true) :=
    primrecRel_testBit.comp hH he
  let q : (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) → ℕ × ℕ × ℕ × ℕ × ℕ :=
    fun p => (p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.1)
  have hq : Primrec q := by
    refine Primrec.pair (Primrec.fst.comp Primrec.snd) ?_
    refine Primrec.pair hk ?_
    refine Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) ?_
    refine Primrec.pair
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) he
  have h2 : PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ∀ i < k p, EdgeMatches p.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 p.1 i) :=
    (primrecPred_forall_lt (Primrec.fst.comp Primrec.snd)
      primrec_edgeMatches.primrecRel).comp hq
  exact h1.and h2

private lemma primrec_hasEdgeAt :
    PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      HasEdgeAt p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 p.1) := by
  let q : (ℕ × (ℕ × ℕ × ℕ × ℕ)) → ℕ × ℕ × ℕ × ℕ × ℕ :=
    fun p => (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.1)
  have hq : Primrec q :=
    Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
            Primrec.fst)))
  exact (primrecPred_exists_lt
    (primrec_pow.comp (Primrec.const 2) Primrec.fst)
    primrec_edgeAt.primrecRel).comp hq

private lemma primrec_allEdges :
    PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ) =>
      AllEdges p.2.1 p.2.2.1 p.2.2.2 p.1) := by
  let q : (ℕ × (ℕ × ℕ × ℕ)) → ℕ × ℕ × ℕ × ℕ :=
    fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
  have hq : Primrec q :=
    Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst))
  exact (primrecPred_forall_lt
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    primrec_hasEdgeAt.primrecRel).comp hq

private lemma primrec_allLtN :
    PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ) =>
      AllLtN p.2.1 p.2.2.2 p.1) := by
  have hinner : PrimrecPred (fun r : ℕ × (ℕ × (ℕ × ℕ × ℕ)) =>
      digit (r.2.2.1 + 1) r.2.1 r.1 < r.2.2.1) := by
    let B : (ℕ × (ℕ × (ℕ × ℕ × ℕ))) → ℕ := fun r => r.2.2.1 + 1
    let code : (ℕ × (ℕ × (ℕ × ℕ × ℕ))) → ℕ := fun r => r.2.1
    let n : (ℕ × (ℕ × (ℕ × ℕ × ℕ))) → ℕ := fun r => r.2.2.1
    have hn : Primrec n := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hB : Primrec B := Primrec.nat_add.comp hn (Primrec.const 1)
    have hcode : Primrec code := Primrec.fst.comp Primrec.snd
    have hdig : Primrec (fun r => digit (B r) (code r) r.1) :=
      primrec_digit.comp ((Primrec.pair hB hcode).pair Primrec.fst)
    exact Primrec.nat_lt.comp hdig hn
  exact primrecPred_forall_lt
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    hinner.primrecRel

private lemma primrec_allDistinct :
    PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ) =>
      AllDistinct p.2.1 p.2.2.2 p.1) := by
  have hPair : PrimrecPred (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      p.2.1 ≠ p.2.2 → digit p.1.1 p.1.2 p.2.1 ≠ digit p.1.1 p.1.2 p.2.2) := by
    have hd₁ : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => digit p.1.1 p.1.2 p.2.1) :=
      primrec_digit.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
    have hd₂ : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => digit p.1.1 p.1.2 p.2.2) :=
      primrec_digit.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
    exact primrecPred_imp
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).not
      (Primrec.eq.comp hd₁ hd₂).not
  have hR2 : PrimrecRel (fun i₂ (s : (ℕ × ℕ) × (ℕ × ℕ)) =>
      s.2.2 ≠ i₂ → digit s.1.1 s.1.2 s.2.2 ≠ digit s.1.1 s.1.2 i₂) :=
    hPair.comp
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst))
  have hForall2 : PrimrecPred (fun s : (ℕ × ℕ) × (ℕ × ℕ) =>
      ∀ i₂ < s.2.1, s.2.2 ≠ i₂ → digit s.1.1 s.1.2 s.2.2 ≠ digit s.1.1 s.1.2 i₂) :=
    primrecPred_forall_lt (Primrec.fst.comp Primrec.snd) hR2
  have hR1 : PrimrecRel (fun i₁ (t : (ℕ × ℕ) × ℕ) =>
      ∀ i₂ < t.2, i₁ ≠ i₂ → digit t.1.1 t.1.2 i₁ ≠ digit t.1.1 t.1.2 i₂) :=
    hForall2.comp
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp Primrec.snd).pair Primrec.fst))
  have hForall1 : PrimrecPred (fun t : (ℕ × ℕ) × ℕ =>
      ∀ i₁ < t.2, ∀ i₂ < t.2, i₁ ≠ i₂ → digit t.1.1 t.1.2 i₁ ≠ digit t.1.1 t.1.2 i₂) :=
    primrecPred_forall_lt Primrec.snd hR1
  have hq : Primrec (fun p : ℕ × (ℕ × ℕ × ℕ) => ((p.2.1 + 1, p.1), p.2.2.2)) :=
    ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)).pair Primrec.fst).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact hForall1.comp hq

private lemma primrec_hasCode :
    PrimrecPred (fun p : ℕ × (ℕ × ℕ) => HasCode p.2.1 p.2.2 p.1) := by
  have h3 : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => 3 ≤ p.1) :=
    Primrec.nat_le.comp (Primrec.const 3) Primrec.fst
  have hbody : PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ) =>
      AllLtN p.2.1 p.2.2.2 p.1 ∧ AllDistinct p.2.1 p.2.2.2 p.1 ∧
        AllEdges p.2.1 p.2.2.1 p.2.2.2 p.1) :=
    primrec_allLtN.and (primrec_allDistinct.and primrec_allEdges)
  have hex : PrimrecPred (fun p : ℕ × (ℕ × ℕ) =>
      ∃ code < (p.2.1 + 1) ^ p.1,
        AllLtN p.2.1 p.1 code ∧ AllDistinct p.2.1 p.1 code ∧ AllEdges p.2.1 p.2.2 p.1 code) := by
    let q : (ℕ × (ℕ × ℕ)) → (ℕ × ℕ × ℕ) := fun p => (p.2.1, p.2.2, p.1)
    have hq : Primrec q :=
      Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair (Primrec.snd.comp Primrec.snd) Primrec.fst)
    have hb : Primrec (fun r : ℕ × ℕ × ℕ => (r.1 + 1) ^ r.2.2) :=
      primrec_pow.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
        (Primrec.snd.comp Primrec.snd)
    exact (primrecPred_exists_lt hb hbody.primrecRel).comp hq
  exact h3.and hex

private lemma primrecRel_specialCycleArith : PrimrecRel SpecialCycleArith := by
  change PrimrecPred (fun p : ℕ × ℕ => ∃ k < p.1 + 1, HasCode p.1 p.2 k)
  exact primrecPred_exists_lt
    (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
    primrec_hasCode.primrecRel

private def Eligible (H : ℕ) (p : ℕ × Bool) : Prop :=
  (p.2 = true ∨ H.testBit 0 = false) ∧ ¬ SpecialCycleArith p.1 H

private lemma primrecRel_eligible : PrimrecRel Eligible := by
  have h1 : PrimrecRel (fun (_ : ℕ) (p : ℕ × Bool) => p.2 = true) :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true)
  have h2 : PrimrecRel (fun (H : ℕ) (_ : ℕ × Bool) => H.testBit 0 = false) :=
    (primrecRel_testBit.comp Primrec.fst (Primrec.const 0)).not.of_eq fun ⟨H, _⟩ => by
      simp only [Bool.not_eq_true]
  have h3 : PrimrecRel (fun (H : ℕ) (p : ℕ × Bool) => ¬ SpecialCycleArith p.1 H) :=
    (primrecRel_specialCycleArith.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).not
  exact (h1.or h2).and h3

section Generate
open Classical

private noncomputable def generate (n : ℕ) (emptyOK : Bool) : List ℕ :=
  (List.range (2 ^ (2 ^ n))).filter (fun H => Eligible H (n, emptyOK))

private lemma primrec₂_generate : Primrec₂ generate := by
  change Primrec (fun p : ℕ × Bool => generate p.1 p.2)
  have h := (PrimrecRel.listFilter primrecRel_eligible).comp
    (Primrec.list_range.comp
      (primrec_pow.comp (Primrec.const 2) (primrec_pow.comp (Primrec.const 2) Primrec.fst)))
    Primrec.id
  exact h.of_eq fun p => rfl

end Generate

theorem OMA.solution : type_of% @OMA.S_mo_494933.main := by
  refine ⟨generate, primrec₂_generate.to_comp, fun n emptyOK => ⟨?_, fun H => ?_⟩⟩
  · exact List.Nodup.filter _ List.nodup_range
  · classical
    simp only [generate, List.mem_filter, List.mem_range]
    rw [decide_eq_true_eq]
    simp only [Eligible, specialCycle_iff_arith]
