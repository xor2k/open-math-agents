import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1

-- Step mo-365710.R1.H3.R1.H4.R1.H3: hypothesis H3 of reduction mo-365710.R1.H3.R1.H4.R1
-- Credit: @ordinarybob
-- Simplicity of the 2nd Weyl algebra over a characteristic zero field.

namespace OMA.P_mo_365710_R1_H3_R1_H4_R1_H3

open OMA.S_mo_365710

section WeylSimplicity

variable {L : Type} [Field L]

private abbrev W (L : Type) [Field L] := WeylAlgebra L 2
private abbrev qW (L : Type) [Field L] : Operators L 2 →+* W L :=
  RingCon.mk' (ringConGen (WeylRel L 2))
private abbrev x0 : W L := qW L (FreeAlgebra.ι L (.inl 0))
private abbrev x1 : W L := qW L (FreeAlgebra.ι L (.inl 1))
private abbrev d0 : W L := qW L (FreeAlgebra.ι L (.inr 0))
private abbrev d1 : W L := qW L (FreeAlgebra.ι L (.inr 1))

private lemma rel_eq {a b : Operators L 2} (h : WeylRel L 2 a b) : qW L a = qW L b :=
  Quotient.sound' (RingConGen.Rel.of _ _ h)

private lemma comm_x0_x1 : Commute (x0 (L := L)) (x1 (L := L)) := by
  simpa only [Commute, SemiconjBy, x0, x1, ← map_mul] using rel_eq (WeylRel.positions (0 : Fin 2) 1)

private lemma comm_d0_d1 : Commute (d0 (L := L)) (d1 (L := L)) := by
  simpa only [Commute, SemiconjBy, d0, d1, ← map_mul] using rel_eq (WeylRel.derivatives (0 : Fin 2) 1)

private lemma comm_d0_x1 : Commute (d0 (L := L)) (x1 (L := L)) := by
  have h := rel_eq (L := L) (WeylRel.mixed (0 : Fin 2) 1)
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simpa only [Commute, SemiconjBy, d0, x1, hne, ↓reduceIte, add_zero, map_mul] using h

private lemma comm_d1_x0 : Commute (d1 (L := L)) (x0 (L := L)) := by
  have h := rel_eq (L := L) (WeylRel.mixed (1 : Fin 2) 0)
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simpa only [Commute, SemiconjBy, d1, x0, hne, ↓reduceIte, add_zero, map_mul] using h

private lemma d0_mul_x0 : (d0 (L := L)) * x0 = x0 * d0 + 1 := by
  have h := rel_eq (L := L) (WeylRel.mixed (0 : Fin 2) 0)
  simpa only [d0, x0, ↓reduceIte, map_mul, map_add, map_one] using h

private lemma d1_mul_x1 : (d1 (L := L)) * x1 = x1 * d1 + 1 := by
  have h := rel_eq (L := L) (WeylRel.mixed (1 : Fin 2) 1)
  simpa only [d1, x1, ↓reduceIte, map_mul, map_add, map_one] using h

private lemma weyl_pow_left {R : Type*} [Ring R] {d x : R} (hdx : d * x = x * d + 1) :
    ∀ k : ℕ, d * x ^ k = x ^ k * d + (k : R) * x ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := weyl_pow_left hdx k
    cases k with
    | zero =>
      simp [hdx]
    | succ k' =>
      have hnat : ((k' + 1 : ℕ) : R) * x = x * ((k' + 1 : ℕ) : R) :=
        (Nat.cast_commute (k' + 1) x).eq
      simp only [Nat.add_sub_cancel] at ih ⊢
      calc
        d * x ^ (k' + 1 + 1) = (d * x) * x ^ (k' + 1) := by rw [pow_succ', mul_assoc]
        _ = (x * d + 1) * x ^ (k' + 1) := by rw [hdx]
        _ = x * (d * x ^ (k' + 1)) + x ^ (k' + 1) := by rw [add_mul, one_mul, mul_assoc]
        _ = x * (x ^ (k' + 1) * d + ((k' + 1 : ℕ) : R) * x ^ k') + x ^ (k' + 1) := by rw [ih]
        _ = x ^ (k' + 1 + 1) * d + (x * ((k' + 1 : ℕ) : R)) * x ^ k' + x ^ (k' + 1) := by
          rw [mul_add, ← mul_assoc x (x ^ (k' + 1)), ← pow_succ', ← mul_assoc x]
        _ = x ^ (k' + 1 + 1) * d + ((k' + 1 : ℕ) : R) * x ^ (k' + 1) + x ^ (k' + 1) := by
          rw [← hnat, mul_assoc, ← pow_succ']
        _ = x ^ (k' + 1 + 1) * d + ((k' + 1 + 1 : ℕ) : R) * x ^ (k' + 1) := by
          rw [add_assoc, ← add_one_mul, ← Nat.cast_succ]

private lemma weyl_pow_right {R : Type*} [Ring R] {d x : R} (hdx : d * x = x * d + 1) :
    ∀ k : ℕ, d ^ k * x = x * d ^ k + (k : R) * d ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := weyl_pow_right hdx k
    cases k with
    | zero =>
      simp [hdx]
    | succ k' =>
      have hnat : d * ((k' + 1 : ℕ) : R) = ((k' + 1 : ℕ) : R) * d :=
        (Nat.cast_commute (k' + 1) d).symm.eq
      simp only [Nat.add_sub_cancel] at ih ⊢
      calc
        d ^ (k' + 1 + 1) * x = d * (d ^ (k' + 1) * x) := by rw [pow_succ', mul_assoc]
        _ = d * (x * d ^ (k' + 1) + ((k' + 1 : ℕ) : R) * d ^ k') := by rw [ih]
        _ = (d * x) * d ^ (k' + 1) + (d * ((k' + 1 : ℕ) : R)) * d ^ k' := by
          rw [mul_add, ← mul_assoc d x, ← mul_assoc d]
        _ = (x * d + 1) * d ^ (k' + 1) + ((k' + 1 : ℕ) : R) * (d * d ^ k') := by
          rw [hdx, hnat, mul_assoc]
        _ = x * d ^ (k' + 1 + 1) + d ^ (k' + 1) + ((k' + 1 : ℕ) : R) * d ^ (k' + 1) := by
          rw [add_mul, one_mul, mul_assoc, ← pow_succ', ← pow_succ']
        _ = x * d ^ (k' + 1 + 1) + ((k' + 1 + 1 : ℕ) : R) * d ^ (k' + 1) := by
          rw [add_assoc, add_comm (d ^ (k' + 1)), ← add_one_mul, ← Nat.cast_succ]

private abbrev Idx := ℕ × ℕ × ℕ × ℕ

private def monW (e : Idx) : W L :=
  (x0 (L := L)) ^ e.1 * x1 ^ e.2.1 * d0 ^ e.2.2.1 * d1 ^ e.2.2.2

private noncomputable def evalW (P : Idx →₀ L) : W L :=
  P.sum fun e r => algebraMap L (W L) r * monW e

private lemma evalW_zero : evalW (L := L) 0 = 0 := by
  simp [evalW]

private lemma evalW_single (e : Idx) (r : L) :
    evalW (L := L) (Finsupp.single e r) = algebraMap L (W L) r * monW e := by
  simp [evalW]

private lemma evalW_add (P Q : Idx →₀ L) :
    evalW (L := L) (P + Q) = evalW P + evalW Q := by
  unfold evalW
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; rw [map_add, add_mul]

private lemma evalW_sum {α : Type*} (s : Finset α) (f : α → Idx →₀ L) :
    evalW (L := L) (∑ i ∈ s, f i) = ∑ i ∈ s, evalW (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalW_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalW_add, ih]

private lemma evalW_finsupp_sum {α : Type*} {M : Type*} [Zero M]
    (g : α →₀ M) (f : α → M → Idx →₀ L) :
    evalW (L := L) (g.sum f) = g.sum (fun a m => evalW (f a m)) := by
  unfold Finsupp.sum
  exact evalW_sum g.support (fun a => f a (g a))

private lemma monW_mul_d1 (a b c d : ℕ) :
    monW (L := L) (a, b, c, d) * d1 = monW (a, b, c, d + 1) := by
  simp only [monW, pow_succ, mul_assoc]

private lemma monW_mul_d0 (a b c d : ℕ) :
    monW (L := L) (a, b, c, d) * d0 = monW (a, b, c + 1, d) := by
  have hc : (d1 (L := L)) ^ d * d0 = d0 * d1 ^ d :=
    (comm_d0_d1.symm.pow_left d).eq
  simp only [monW]
  calc
    x0 ^ a * x1 ^ b * d0 ^ c * d1 ^ d * d0
        = x0 ^ a * x1 ^ b * d0 ^ c * (d1 ^ d * d0) := by simp only [mul_assoc]
    _ = x0 ^ a * x1 ^ b * d0 ^ c * (d0 * d1 ^ d) := by rw [hc]
    _ = x0 ^ a * x1 ^ b * (d0 ^ c * d0) * d1 ^ d := by simp only [mul_assoc]
    _ = x0 ^ a * x1 ^ b * d0 ^ (c + 1) * d1 ^ d := by rw [← pow_succ]

private lemma monW_mul_x1 (a b c d : ℕ) :
    monW (L := L) (a, b, c, d) * x1 =
      monW (a, b + 1, c, d) + algebraMap L (W L) (d : L) * monW (a, b, c, d - 1) := by
  have hc0 : (d0 (L := L)) ^ c * x1 = x1 * d0 ^ c := (comm_d0_x1.pow_left c).eq
  have h1 := weyl_pow_right (d1_mul_x1 (L := L)) d
  have hnat : (d : W L) = algebraMap L (W L) (d : L) := by simp
  simp only [monW]
  rw [mul_assoc (x0 ^ a * x1 ^ b * d0 ^ c) (d1 ^ d) x1, h1, mul_add]
  congr 1
  · calc
      (x0 (L := L)) ^ a * x1 ^ b * d0 ^ c * (x1 * d1 ^ d)
          = x0 ^ a * x1 ^ b * (d0 ^ c * x1) * d1 ^ d := by simp only [mul_assoc]
      _ = x0 ^ a * x1 ^ b * (x1 * d0 ^ c) * d1 ^ d := by rw [hc0]
      _ = x0 ^ a * (x1 ^ b * x1) * d0 ^ c * d1 ^ d := by simp only [mul_assoc]
      _ = x0 ^ a * x1 ^ (b + 1) * d0 ^ c * d1 ^ d := by rw [← pow_succ]
  · rw [hnat, ← mul_assoc, ← Algebra.commutes (d : L) (x0 ^ a * x1 ^ b * d0 ^ c), mul_assoc]

private lemma monW_mul_x0 (a b c d : ℕ) :
    monW (L := L) (a, b, c, d) * x0 =
      monW (a + 1, b, c, d) + algebraMap L (W L) (c : L) * monW (a, b, c - 1, d) := by
  have hcd1 : (d1 (L := L)) ^ d * x0 = x0 * d1 ^ d := (comm_d1_x0.pow_left d).eq
  have hcx1 : (x1 (L := L)) ^ b * x0 = x0 * x1 ^ b := (comm_x0_x1.symm.pow_left b).eq
  have h0 := weyl_pow_right (d0_mul_x0 (L := L)) c
  have hnat : (c : W L) = algebraMap L (W L) (c : L) := by simp
  simp only [monW]
  calc
    x0 ^ a * x1 ^ b * d0 ^ c * d1 ^ d * x0
        = x0 ^ a * x1 ^ b * d0 ^ c * (d1 ^ d * x0) := by simp only [mul_assoc]
    _ = x0 ^ a * x1 ^ b * d0 ^ c * (x0 * d1 ^ d) := by rw [hcd1]
    _ = x0 ^ a * x1 ^ b * (d0 ^ c * x0) * d1 ^ d := by simp only [mul_assoc]
    _ = x0 ^ a * x1 ^ b * (x0 * d0 ^ c + (c : W L) * d0 ^ (c - 1)) * d1 ^ d := by rw [h0]
    _ = x0 ^ a * x1 ^ b * (x0 * d0 ^ c) * d1 ^ d +
          x0 ^ a * x1 ^ b * ((c : W L) * d0 ^ (c - 1)) * d1 ^ d := by rw [mul_add, add_mul]
    _ = x0 ^ (a + 1) * x1 ^ b * d0 ^ c * d1 ^ d +
          algebraMap L (W L) (c : L) * (x0 ^ a * x1 ^ b * d0 ^ (c - 1) * d1 ^ d) := by
        congr 1
        · calc
            x0 ^ a * x1 ^ b * (x0 * d0 ^ c) * d1 ^ d
                = x0 ^ a * (x1 ^ b * x0) * d0 ^ c * d1 ^ d := by simp only [mul_assoc]
            _ = x0 ^ a * (x0 * x1 ^ b) * d0 ^ c * d1 ^ d := by rw [hcx1]
            _ = (x0 ^ a * x0) * x1 ^ b * d0 ^ c * d1 ^ d := by simp only [mul_assoc]
            _ = x0 ^ (a + 1) * x1 ^ b * d0 ^ c * d1 ^ d := by rw [← pow_succ]
        · rw [hnat, ← mul_assoc (x0 ^ a * x1 ^ b),
              ← Algebra.commutes (c : L) (x0 ^ a * x1 ^ b)]
          simp only [mul_assoc]

private lemma range_evalW_mul_gen (P : Idx →₀ L) (g : Fin 2 ⊕ Fin 2) :
    ∃ Q : Idx →₀ L, evalW (L := L) P * qW L (FreeAlgebra.ι L g) = evalW Q := by
  have step_single : ∀ (e : Idx) (r : L),
      ∃ Q : Idx →₀ L, (algebraMap L (W L) r * monW e) * qW L (FreeAlgebra.ι L g) = evalW Q := by
    intro ⟨a, b, c, d⟩ r
    rcases g with i | i <;> fin_cases i
    · refine ⟨Finsupp.single (a + 1, b, c, d) r + Finsupp.single (a, b, c - 1, d) (r * (c : L)), ?_⟩
      change algebraMap L (W L) r * monW (a, b, c, d) * x0 = _
      rw [mul_assoc, monW_mul_x0, mul_add, evalW_add, evalW_single, evalW_single, map_mul, mul_assoc]
    · refine ⟨Finsupp.single (a, b + 1, c, d) r + Finsupp.single (a, b, c, d - 1) (r * (d : L)), ?_⟩
      change algebraMap L (W L) r * monW (a, b, c, d) * x1 = _
      rw [mul_assoc, monW_mul_x1, mul_add, evalW_add, evalW_single, evalW_single, map_mul, mul_assoc]
    · refine ⟨Finsupp.single (a, b, c + 1, d) r, ?_⟩
      change algebraMap L (W L) r * monW (a, b, c, d) * d0 = _
      rw [mul_assoc, monW_mul_d0, evalW_single]
    · refine ⟨Finsupp.single (a, b, c, d + 1) r, ?_⟩
      change algebraMap L (W L) r * monW (a, b, c, d) * d1 = _
      rw [mul_assoc, monW_mul_d1, evalW_single]
  classical
  induction P using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [evalW_zero]⟩
  | add P1 P2 h1 h2 =>
    rcases h1 with ⟨Q1, hQ1⟩
    rcases h2 with ⟨Q2, hQ2⟩
    exact ⟨Q1 + Q2, by rw [evalW_add, add_mul, hQ1, hQ2, evalW_add]⟩
  | single e r =>
    rw [evalW_single]
    exact step_single e r

private lemma evalW_surjective : Function.Surjective (evalW (L := L)) := by
  have hmul : ∀ (p : Operators L 2) (P : Idx →₀ L),
      ∃ Q : Idx →₀ L, evalW (L := L) P * qW L p = evalW Q := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 r =>
      intro P
      refine ⟨r • P, ?_⟩
      have halg : qW L (algebraMap L (Operators L 2) r) = algebraMap L (W L) r := rfl
      rw [halg, ← Algebra.commutes r (evalW P)]
      classical
      induction P using Finsupp.induction_linear with
      | zero => simp [evalW_zero]
      | add P1 P2 h1 h2 => rw [smul_add, evalW_add, evalW_add, mul_add, h1, h2]
      | single e s => rw [Finsupp.smul_single, evalW_single, evalW_single, smul_eq_mul, map_mul, mul_assoc]
    | grade1 g =>
      intro P
      exact range_evalW_mul_gen P g
    | add p1 p2 h1 h2 =>
      intro P
      rcases h1 P with ⟨Q1, hQ1⟩
      rcases h2 P with ⟨Q2, hQ2⟩
      exact ⟨Q1 + Q2, by rw [map_add, mul_add, hQ1, hQ2, evalW_add]⟩
    | mul p1 p2 h1 h2 =>
      intro P
      rcases h1 P with ⟨Q1, hQ1⟩
      rcases h2 Q1 with ⟨Q2, hQ2⟩
      exact ⟨Q2, by rw [map_mul, ← mul_assoc, hQ1, hQ2]⟩
  intro w
  rcases Quotient.exists_rep w with ⟨p, rfl⟩
  rcases hmul p (Finsupp.single (0, 0, 0, 0) 1) with ⟨Q, hQ⟩
  refine ⟨Q, ?_⟩
  have h1 : evalW (L := L) (Finsupp.single (0, 0, 0, 0) 1) = 1 := by
    simp [evalW_single, monW]
  rw [h1, one_mul] at hQ
  exact hQ.symm

private noncomputable def diff0 (P : Idx →₀ L) : Idx →₀ L :=
  P.sum fun e r => match e.1 with
    | 0 => 0
    | a' + 1 => Finsupp.single (a', e.2.1, e.2.2.1, e.2.2.2) (r * ((a' + 1 : ℕ) : L))

private noncomputable def diff1 (P : Idx →₀ L) : Idx →₀ L :=
  P.sum fun e r => match e.2.1 with
    | 0 => 0
    | b' + 1 => Finsupp.single (e.1, b', e.2.2.1, e.2.2.2) (r * ((b' + 1 : ℕ) : L))

private noncomputable def diff2 (P : Idx →₀ L) : Idx →₀ L :=
  P.sum fun e r => match e.2.2.1 with
    | 0 => 0
    | c' + 1 => Finsupp.single (e.1, e.2.1, c', e.2.2.2) (r * ((c' + 1 : ℕ) : L))

private noncomputable def diff3 (P : Idx →₀ L) : Idx →₀ L :=
  P.sum fun e r => match e.2.2.2 with
    | 0 => 0
    | d' + 1 => Finsupp.single (e.1, e.2.1, e.2.2.1, d') (r * ((d' + 1 : ℕ) : L))

private lemma diff0_apply (P : Idx →₀ L) (a b c d : ℕ) :
    diff0 P (a, b, c, d) = P (a + 1, b, c, d) * ((a + 1 : ℕ) : L) := by
  classical
  unfold diff0
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  by_cases hmem : (a + 1, b, c, d) ∈ P.support
  · rw [Finset.sum_eq_single (a + 1, b, c, d)]
    · simp
    · intro e _ hne
      rcases e with ⟨ea, eb, ec, ed⟩
      cases ea with
      | zero => simp
      | succ ea' =>
        simp only [Finsupp.single_apply]
        split_ifs with heq
        · exfalso
          apply hne
          rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
          rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          rfl
        · rfl
    · intro habs; exact (habs hmem).elim
  · have hzero : P (a + 1, b, c, d) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hzero, zero_mul]
    apply Finset.sum_eq_zero
    intro e he
    rcases e with ⟨ea, eb, ec, ed⟩
    cases ea with
    | zero => simp
    | succ ea' =>
      simp only [Finsupp.single_apply]
      split_ifs with heq
      · exfalso
        apply hmem
        rcases Prod.mk.inj heq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        exact he
      · rfl

private lemma diff1_apply (P : Idx →₀ L) (a b c d : ℕ) :
    diff1 P (a, b, c, d) = P (a, b + 1, c, d) * ((b + 1 : ℕ) : L) := by
  classical
  unfold diff1
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  by_cases hmem : (a, b + 1, c, d) ∈ P.support
  · rw [Finset.sum_eq_single (a, b + 1, c, d)]
    · simp
    · intro e _ hne
      rcases e with ⟨ea, eb, ec, ed⟩
      cases eb with
      | zero => simp
      | succ eb' =>
        simp only [Finsupp.single_apply]
        split_ifs with heq
        · exfalso
          apply hne
          rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
          rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          rfl
        · rfl
    · intro habs; exact (habs hmem).elim
  · have hzero : P (a, b + 1, c, d) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hzero, zero_mul]
    apply Finset.sum_eq_zero
    intro e he
    rcases e with ⟨ea, eb, ec, ed⟩
    cases eb with
    | zero => simp
    | succ eb' =>
      simp only [Finsupp.single_apply]
      split_ifs with heq
      · exfalso
        apply hmem
        rcases Prod.mk.inj heq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        exact he
      · rfl

private lemma diff2_apply (P : Idx →₀ L) (a b c d : ℕ) :
    diff2 P (a, b, c, d) = P (a, b, c + 1, d) * ((c + 1 : ℕ) : L) := by
  classical
  unfold diff2
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  by_cases hmem : (a, b, c + 1, d) ∈ P.support
  · rw [Finset.sum_eq_single (a, b, c + 1, d)]
    · simp
    · intro e _ hne
      rcases e with ⟨ea, eb, ec, ed⟩
      cases ec with
      | zero => simp
      | succ ec' =>
        simp only [Finsupp.single_apply]
        split_ifs with heq
        · exfalso
          apply hne
          rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
          rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          rfl
        · rfl
    · intro habs; exact (habs hmem).elim
  · have hzero : P (a, b, c + 1, d) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hzero, zero_mul]
    apply Finset.sum_eq_zero
    intro e he
    rcases e with ⟨ea, eb, ec, ed⟩
    cases ec with
    | zero => simp
    | succ ec' =>
      simp only [Finsupp.single_apply]
      split_ifs with heq
      · exfalso
        apply hmem
        rcases Prod.mk.inj heq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        exact he
      · rfl

private lemma diff3_apply (P : Idx →₀ L) (a b c d : ℕ) :
    diff3 P (a, b, c, d) = P (a, b, c, d + 1) * ((d + 1 : ℕ) : L) := by
  classical
  unfold diff3
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  by_cases hmem : (a, b, c, d + 1) ∈ P.support
  · rw [Finset.sum_eq_single (a, b, c, d + 1)]
    · simp
    · intro e _ hne
      rcases e with ⟨ea, eb, ec, ed⟩
      cases ed with
      | zero => simp
      | succ ed' =>
        simp only [Finsupp.single_apply]
        split_ifs with heq
        · exfalso
          apply hne
          rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
          rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          rfl
        · rfl
    · intro habs; exact (habs hmem).elim
  · have hzero : P (a, b, c, d + 1) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hzero, zero_mul]
    apply Finset.sum_eq_zero
    intro e he
    rcases e with ⟨ea, eb, ec, ed⟩
    cases ed with
    | zero => simp
    | succ ed' =>
      simp only [Finsupp.single_apply]
      split_ifs with heq
      · exfalso
        apply hmem
        rcases Prod.mk.inj heq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        exact he
      · rfl

private lemma evalW_diff0 (P : Idx →₀ L) :
    evalW (L := L) (diff0 P) = d0 * evalW P - evalW P * d0 := by
  unfold diff0
  rw [evalW_finsupp_sum]
  unfold evalW Finsupp.sum
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases e with ⟨a, b, c, d⟩
  have hr : d0 * algebraMap L (W L) (P (a, b, c, d)) =
      algebraMap L (W L) (P (a, b, c, d)) * d0 :=
    (Algebra.commutes (P (a, b, c, d)) d0).symm
  rw [← mul_assoc d0, hr, mul_assoc (algebraMap L (W L) (P (a, b, c, d))),
      mul_assoc (algebraMap L (W L) (P (a, b, c, d))), ← mul_sub]
  have hd0x : d0 * monW (L := L) (a, b, c, d) - monW (a, b, c, d) * d0 =
      algebraMap L (W L) (a : L) * monW (a - 1, b, c, d) := by
    have hdx := weyl_pow_left (d0_mul_x0 (L := L)) a
    have hcx1 : (d0 (L := L)) * x1 ^ b = x1 ^ b * d0 := (comm_d0_x1.pow_right b).eq
    have hcd0 : (d0 (L := L)) * d0 ^ c = d0 ^ c * d0 := (Commute.refl d0).pow_right c
    have hcd1 : (d0 (L := L)) * d1 ^ d = d1 ^ d * d0 := (comm_d0_d1.pow_right d).eq
    have hnat : (a : W L) = algebraMap L (W L) (a : L) := by simp
    have hlhs : d0 * monW (L := L) (a, b, c, d) =
        monW (a, b, c, d) * d0 + algebraMap L (W L) (a : L) * monW (a - 1, b, c, d) := by
      simp only [monW]
      calc
        d0 * (x0 ^ a * x1 ^ b * d0 ^ c * d1 ^ d)
            = (d0 * x0 ^ a) * x1 ^ b * d0 ^ c * d1 ^ d := by simp only [mul_assoc]
        _ = (x0 ^ a * d0 + (a : W L) * x0 ^ (a - 1)) * x1 ^ b * d0 ^ c * d1 ^ d := by rw [hdx]
        _ = x0 ^ a * d0 * x1 ^ b * d0 ^ c * d1 ^ d +
              ((a : W L) * x0 ^ (a - 1)) * x1 ^ b * d0 ^ c * d1 ^ d := by simp only [add_mul]
        _ = x0 ^ a * x1 ^ b * d0 ^ c * d1 ^ d * d0 +
              algebraMap L (W L) (a : L) * (x0 ^ (a - 1) * x1 ^ b * d0 ^ c * d1 ^ d) := by
            congr 1
            · calc
                x0 ^ a * d0 * x1 ^ b * d0 ^ c * d1 ^ d
                    = x0 ^ a * (d0 * x1 ^ b) * d0 ^ c * d1 ^ d := by simp only [mul_assoc]
                _ = x0 ^ a * (x1 ^ b * d0) * d0 ^ c * d1 ^ d := by rw [hcx1]
                _ = x0 ^ a * x1 ^ b * (d0 * d0 ^ c) * d1 ^ d := by simp only [mul_assoc]
                _ = x0 ^ a * x1 ^ b * (d0 ^ c * d0) * d1 ^ d := by rw [hcd0]
                _ = x0 ^ a * x1 ^ b * d0 ^ c * (d0 * d1 ^ d) := by simp only [mul_assoc]
                _ = x0 ^ a * x1 ^ b * d0 ^ c * (d1 ^ d * d0) := by rw [hcd1]
                _ = x0 ^ a * x1 ^ b * d0 ^ c * d1 ^ d * d0 := by simp only [mul_assoc]
            · rw [hnat]; simp only [mul_assoc]
    rw [hlhs, add_sub_cancel_left]
  rw [hd0x]
  cases a with
  | zero => simp
  | succ a' =>
    change evalW (L := L) (Finsupp.single (a', b, c, d) (P (a' + 1, b, c, d) * ((a' + 1 : ℕ) : L))) = _
    rw [evalW_single, map_mul, mul_assoc]
    rfl

private lemma evalW_diff1 (P : Idx →₀ L) :
    evalW (L := L) (diff1 P) = d1 * evalW P - evalW P * d1 := by
  unfold diff1
  rw [evalW_finsupp_sum]
  unfold evalW Finsupp.sum
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases e with ⟨a, b, c, d⟩
  have hr : d1 * algebraMap L (W L) (P (a, b, c, d)) =
      algebraMap L (W L) (P (a, b, c, d)) * d1 :=
    (Algebra.commutes (P (a, b, c, d)) d1).symm
  rw [← mul_assoc d1, hr, mul_assoc (algebraMap L (W L) (P (a, b, c, d))),
      mul_assoc (algebraMap L (W L) (P (a, b, c, d))), ← mul_sub]
  have hd1x : d1 * monW (L := L) (a, b, c, d) - monW (a, b, c, d) * d1 =
      algebraMap L (W L) (b : L) * monW (a, b - 1, c, d) := by
    have hdx := weyl_pow_left (d1_mul_x1 (L := L)) b
    have hcx0 : (d1 (L := L)) * x0 ^ a = x0 ^ a * d1 := (comm_d1_x0.pow_right a).eq
    have hcd0 : (d1 (L := L)) * d0 ^ c = d0 ^ c * d1 := (comm_d0_d1.symm.pow_right c).eq
    have hcd1 : (d1 (L := L)) * d1 ^ d = d1 ^ d * d1 := (Commute.refl d1).pow_right d
    have hnat : (b : W L) = algebraMap L (W L) (b : L) := by simp
    have hlhs : d1 * monW (L := L) (a, b, c, d) =
        monW (a, b, c, d) * d1 + algebraMap L (W L) (b : L) * monW (a, b - 1, c, d) := by
      simp only [monW]
      calc
        d1 * (x0 ^ a * x1 ^ b * d0 ^ c * d1 ^ d)
            = (d1 * x0 ^ a) * x1 ^ b * d0 ^ c * d1 ^ d := by simp only [mul_assoc]
        _ = x0 ^ a * (d1 * x1 ^ b) * d0 ^ c * d1 ^ d := by rw [hcx0]; simp only [mul_assoc]
        _ = x0 ^ a * (x1 ^ b * d1 + (b : W L) * x1 ^ (b - 1)) * d0 ^ c * d1 ^ d := by rw [hdx]
        _ = x0 ^ a * (x1 ^ b * d1) * d0 ^ c * d1 ^ d +
              x0 ^ a * ((b : W L) * x1 ^ (b - 1)) * d0 ^ c * d1 ^ d := by simp only [mul_add, add_mul]
        _ = x0 ^ a * x1 ^ b * d0 ^ c * d1 ^ d * d1 +
              algebraMap L (W L) (b : L) * (x0 ^ a * x1 ^ (b - 1) * d0 ^ c * d1 ^ d) := by
            congr 1
            · calc
                x0 ^ a * (x1 ^ b * d1) * d0 ^ c * d1 ^ d
                    = x0 ^ a * x1 ^ b * (d1 * d0 ^ c) * d1 ^ d := by simp only [mul_assoc]
                _ = x0 ^ a * x1 ^ b * (d0 ^ c * d1) * d1 ^ d := by rw [hcd0]
                _ = x0 ^ a * x1 ^ b * d0 ^ c * (d1 * d1 ^ d) := by simp only [mul_assoc]
                _ = x0 ^ a * x1 ^ b * d0 ^ c * (d1 ^ d * d1) := by rw [hcd1]
                _ = x0 ^ a * x1 ^ b * d0 ^ c * d1 ^ d * d1 := by simp only [mul_assoc]
            · rw [hnat, ← mul_assoc (x0 ^ a), ← Algebra.commutes (b : L) (x0 ^ a)]
              simp only [mul_assoc]
    rw [hlhs, add_sub_cancel_left]
  rw [hd1x]
  cases b with
  | zero => simp
  | succ b' =>
    change evalW (L := L) (Finsupp.single (a, b', c, d) (P (a, b' + 1, c, d) * ((b' + 1 : ℕ) : L))) = _
    rw [evalW_single, map_mul, mul_assoc]
    rfl

private lemma evalW_diff2 (P : Idx →₀ L) :
    evalW (L := L) (diff2 P) = evalW P * x0 - x0 * evalW P := by
  unfold diff2
  rw [evalW_finsupp_sum]
  unfold evalW Finsupp.sum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases e with ⟨a, b, c, d⟩
  have hr : x0 * algebraMap L (W L) (P (a, b, c, d)) =
      algebraMap L (W L) (P (a, b, c, d)) * x0 :=
    (Algebra.commutes (P (a, b, c, d)) x0).symm
  rw [← mul_assoc x0, hr, mul_assoc (algebraMap L (W L) (P (a, b, c, d))),
      mul_assoc (algebraMap L (W L) (P (a, b, c, d))), ← mul_sub]
  have hx0 : monW (L := L) (a, b, c, d) * x0 - x0 * monW (a, b, c, d) =
      algebraMap L (W L) (c : L) * monW (a, b, c - 1, d) := by
    rw [monW_mul_x0]
    have hlhs : x0 * monW (L := L) (a, b, c, d) = monW (a + 1, b, c, d) := by
      simp only [monW, pow_succ', mul_assoc]
    rw [hlhs, add_sub_cancel_left]
  rw [hx0]
  cases c with
  | zero => simp
  | succ c' =>
    change evalW (L := L) (Finsupp.single (a, b, c', d) (P (a, b, c' + 1, d) * ((c' + 1 : ℕ) : L))) = _
    rw [evalW_single, map_mul, mul_assoc]
    rfl

private lemma evalW_diff3 (P : Idx →₀ L) :
    evalW (L := L) (diff3 P) = evalW P * x1 - x1 * evalW P := by
  unfold diff3
  rw [evalW_finsupp_sum]
  unfold evalW Finsupp.sum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases e with ⟨a, b, c, d⟩
  have hr : x1 * algebraMap L (W L) (P (a, b, c, d)) =
      algebraMap L (W L) (P (a, b, c, d)) * x1 :=
    (Algebra.commutes (P (a, b, c, d)) x1).symm
  rw [← mul_assoc x1, hr, mul_assoc (algebraMap L (W L) (P (a, b, c, d))),
      mul_assoc (algebraMap L (W L) (P (a, b, c, d))), ← mul_sub]
  have hx1 : monW (L := L) (a, b, c, d) * x1 - x1 * monW (a, b, c, d) =
      algebraMap L (W L) (d : L) * monW (a, b, c, d - 1) := by
    rw [monW_mul_x1]
    have hcx0 : (x1 (L := L)) * x0 ^ a = x0 ^ a * x1 := (comm_x0_x1.symm.pow_right a).eq
    have hlhs : x1 * monW (L := L) (a, b, c, d) = monW (a, b + 1, c, d) := by
      simp only [monW]
      calc
        x1 * (x0 ^ a * x1 ^ b * d0 ^ c * d1 ^ d)
            = (x1 * x0 ^ a) * x1 ^ b * d0 ^ c * d1 ^ d := by simp only [mul_assoc]
        _ = x0 ^ a * (x1 * x1 ^ b) * d0 ^ c * d1 ^ d := by rw [hcx0]; simp only [mul_assoc]
        _ = x0 ^ a * x1 ^ (b + 1) * d0 ^ c * d1 ^ d := by rw [← pow_succ']
    rw [hlhs, add_sub_cancel_left]
  rw [hx1]
  cases d with
  | zero => simp
  | succ d' =>
    change evalW (L := L) (Finsupp.single (a, b, c, d') (P (a, b, c, d' + 1) * ((d' + 1 : ℕ) : L))) = _
    rw [evalW_single, map_mul, mul_assoc]
    rfl

private def idxDeg (e : Idx) : ℕ := e.1 + e.2.1 + e.2.2.1 + e.2.2.2

private noncomputable def polyDeg (P : Idx →₀ L) : ℕ :=
  P.support.sup idxDeg

private lemma polyDeg_diff0_lt {P : Idx →₀ L} (hpos : 0 < polyDeg P) :
    polyDeg (diff0 P) < polyDeg P := by
  have hle : polyDeg (diff0 P) ≤ polyDeg P - 1 := by
    unfold polyDeg
    refine Finset.sup_le fun e he => ?_
    rcases e with ⟨a, b, c, d⟩
    have hne : diff0 P (a, b, c, d) ≠ 0 := Finsupp.mem_support_iff.mp he
    rw [diff0_apply] at hne
    have hp : (a + 1, b, c, d) ∈ P.support :=
      Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hsup : idxDeg (a + 1, b, c, d) ≤ P.support.sup idxDeg := Finset.le_sup hp
    simp only [idxDeg] at hsup ⊢
    omega
  omega

private lemma polyDeg_diff1_lt {P : Idx →₀ L} (hpos : 0 < polyDeg P) :
    polyDeg (diff1 P) < polyDeg P := by
  have hle : polyDeg (diff1 P) ≤ polyDeg P - 1 := by
    unfold polyDeg
    refine Finset.sup_le fun e he => ?_
    rcases e with ⟨a, b, c, d⟩
    have hne : diff1 P (a, b, c, d) ≠ 0 := Finsupp.mem_support_iff.mp he
    rw [diff1_apply] at hne
    have hp : (a, b + 1, c, d) ∈ P.support :=
      Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hsup : idxDeg (a, b + 1, c, d) ≤ P.support.sup idxDeg := Finset.le_sup hp
    simp only [idxDeg] at hsup ⊢
    omega
  omega

private lemma polyDeg_diff2_lt {P : Idx →₀ L} (hpos : 0 < polyDeg P) :
    polyDeg (diff2 P) < polyDeg P := by
  have hle : polyDeg (diff2 P) ≤ polyDeg P - 1 := by
    unfold polyDeg
    refine Finset.sup_le fun e he => ?_
    rcases e with ⟨a, b, c, d⟩
    have hne : diff2 P (a, b, c, d) ≠ 0 := Finsupp.mem_support_iff.mp he
    rw [diff2_apply] at hne
    have hp : (a, b, c + 1, d) ∈ P.support :=
      Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hsup : idxDeg (a, b, c + 1, d) ≤ P.support.sup idxDeg := Finset.le_sup hp
    simp only [idxDeg] at hsup ⊢
    omega
  omega

private lemma polyDeg_diff3_lt {P : Idx →₀ L} (hpos : 0 < polyDeg P) :
    polyDeg (diff3 P) < polyDeg P := by
  have hle : polyDeg (diff3 P) ≤ polyDeg P - 1 := by
    unfold polyDeg
    refine Finset.sup_le fun e he => ?_
    rcases e with ⟨a, b, c, d⟩
    have hne : diff3 P (a, b, c, d) ≠ 0 := Finsupp.mem_support_iff.mp he
    rw [diff3_apply] at hne
    have hp : (a, b, c, d + 1) ∈ P.support :=
      Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hsup : idxDeg (a, b, c, d + 1) ≤ P.support.sup idxDeg := Finset.le_sup hp
    simp only [idxDeg] at hsup ⊢
    omega
  omega

private lemma evalW_ker_eq_zero [CharZero L] {D : Type} [DivisionRing D]
    (Φ : W L →+* D) : ∀ (N : ℕ) (P : Idx →₀ L), polyDeg P ≤ N → Φ (evalW P) = 0 → P = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro P hdeg hker
    by_cases hpos : 0 < polyDeg P
    · have h0 : diff0 P = 0 := by
        apply ih (polyDeg (diff0 P)) (lt_of_lt_of_le (polyDeg_diff0_lt hpos) hdeg) _ le_rfl
        rw [evalW_diff0, map_sub, map_mul, map_mul, hker, mul_zero, zero_mul, sub_self]
      have h1 : diff1 P = 0 := by
        apply ih (polyDeg (diff1 P)) (lt_of_lt_of_le (polyDeg_diff1_lt hpos) hdeg) _ le_rfl
        rw [evalW_diff1, map_sub, map_mul, map_mul, hker, mul_zero, zero_mul, sub_self]
      have h2 : diff2 P = 0 := by
        apply ih (polyDeg (diff2 P)) (lt_of_lt_of_le (polyDeg_diff2_lt hpos) hdeg) _ le_rfl
        rw [evalW_diff2, map_sub, map_mul, map_mul, hker, mul_zero, zero_mul, sub_self]
      have h3 : diff3 P = 0 := by
        apply ih (polyDeg (diff3 P)) (lt_of_lt_of_le (polyDeg_diff3_lt hpos) hdeg) _ le_rfl
        rw [evalW_diff3, map_sub, map_mul, map_mul, hker, mul_zero, zero_mul, sub_self]
      have hdeg0 : polyDeg P = 0 := by
        apply Nat.eq_zero_of_le_zero
        unfold polyDeg
        refine Finset.sup_le fun e he => ?_
        rcases e with ⟨a, b, c, d⟩
        have hpne : P (a, b, c, d) ≠ 0 := Finsupp.mem_support_iff.mp he
        have ha : a = 0 := by
          cases a with
          | zero => rfl
          | succ a' =>
            have h0a := congrArg (fun f : Idx →₀ L => f (a', b, c, d)) h0
            rw [diff0_apply, Finsupp.zero_apply] at h0a
            have hnz : ((a' + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a')
            exact (hpne ((mul_eq_zero.mp h0a).resolve_right hnz)).elim
        have hb : b = 0 := by
          cases b with
          | zero => rfl
          | succ b' =>
            have h1b := congrArg (fun f : Idx →₀ L => f (a, b', c, d)) h1
            rw [diff1_apply, Finsupp.zero_apply] at h1b
            have hnz : ((b' + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b')
            exact (hpne ((mul_eq_zero.mp h1b).resolve_right hnz)).elim
        have hc : c = 0 := by
          cases c with
          | zero => rfl
          | succ c' =>
            have h2c := congrArg (fun f : Idx →₀ L => f (a, b, c', d)) h2
            rw [diff2_apply, Finsupp.zero_apply] at h2c
            have hnz : ((c' + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c')
            exact (hpne ((mul_eq_zero.mp h2c).resolve_right hnz)).elim
        have hd : d = 0 := by
          cases d with
          | zero => rfl
          | succ d' =>
            have h3d := congrArg (fun f : Idx →₀ L => f (a, b, c, d')) h3
            rw [diff3_apply, Finsupp.zero_apply] at h3d
            have hnz : ((d' + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d')
            exact (hpne ((mul_eq_zero.mp h3d).resolve_right hnz)).elim
        simp [idxDeg, ha, hb, hc, hd]
      omega
    · have hdeg0 : polyDeg P = 0 := by omega
      have honly : ∀ e ∈ P.support, e = (0, 0, 0, 0) := by
        intro e he
        have hle : idxDeg e ≤ 0 := hdeg0 ▸ Finset.le_sup he
        rcases e with ⟨a, b, c, d⟩
        simp only [idxDeg] at hle
        have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        have hc : c = 0 := by omega
        have hd : d = 0 := by omega
        simp [ha, hb, hc, hd]
      have hPeq : P = Finsupp.single (0, 0, 0, 0) (P (0, 0, 0, 0)) := by
        ext e
        by_cases he : e = (0, 0, 0, 0)
        · subst he; simp
        · rw [Finsupp.single_apply, if_neg (Ne.symm he)]
          by_contra hne
          exact he (honly e (Finsupp.mem_support_iff.mpr hne))
      set r := P (0, 0, 0, 0)
      have heval : evalW (L := L) P = algebraMap L (W L) r := by
        rw [hPeq, evalW_single]
        simp [monW]
      have hr0 : r = 0 := by
        by_contra hrne
        have h1 : Φ (algebraMap L (W L) r) * Φ (algebraMap L (W L) r⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ hrne, map_one, map_one]
        rw [← heval, hker, zero_mul] at h1
        exact zero_ne_one h1
      rw [hPeq, hr0, Finsupp.single_zero]

end WeylSimplicity

end OMA.P_mo_365710_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1_H4_R1.H3 := by
  intro L _ _ D _ Φ
  rw [injective_iff_map_eq_zero]
  intro w hw
  rcases OMA.P_mo_365710_R1_H3_R1_H4_R1_H3.evalW_surjective w with ⟨P, rfl⟩
  have hP := OMA.P_mo_365710_R1_H3_R1_H4_R1_H3.evalW_ker_eq_zero Φ
    (OMA.P_mo_365710_R1_H3_R1_H4_R1_H3.polyDeg P) P le_rfl hw
  rw [hP, OMA.P_mo_365710_R1_H3_R1_H4_R1_H3.evalW_zero]
