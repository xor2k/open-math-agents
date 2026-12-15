import OMAStatements.S_mo_464184
import Mathlib.Tactic.Ring

namespace OMA.S_mo_464184_Proof

open OMA.S_mo_464184

private lemma sumFin_zero : {n : Nat} → sumFin (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [sumFin, sumFin_zero]
    rfl

private lemma sumFin_const : {n : Nat} → (c : Int) → sumFin (fun _ : Fin n => c) = (n : Int) * c
  | 0, _ => by simp [sumFin]
  | n + 1, c => by
    simp only [sumFin, sumFin_const, Nat.cast_add, Nat.cast_one]
    ring

private lemma sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := congrArg sumFin (funext h)

private lemma sumFin_neg : {n : Nat} → (f : Fin n → Int) → sumFin (fun i => -f i) = -sumFin f
  | 0, _ => rfl
  | n + 1, f => by
    simp only [sumFin, sumFin_neg]
    omega

private lemma sumFin_sub : {n : Nat} → (f g : Fin n → Int) →
    sumFin (fun i => f i - g i) = sumFin f - sumFin g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumFin, sumFin_sub]
    omega

private lemma countHit_true : {n : Nat} → countHit (fun _ : Fin n => true) = n
  | 0 => rfl
  | n + 1 => by
    simp only [countHit, ↓reduceIte, countHit_true]

private lemma sumFin_ite_one : {n : Nat} → (hit : Fin n → Bool) →
    sumFin (fun i => if hit i then (1 : Int) else 0) = (countHit hit : Int)
  | 0, _ => rfl
  | n + 1, hit => by
    simp only [sumFin, countHit, sumFin_ite_one]
    cases hit (Fin.last n) <;> simp

private lemma sumFin_add_ite : {n : Nat} → (f : Fin n → Int) → (hit : Fin n → Bool) →
    sumFin (fun i => if hit i then f i + 1 else f i) = sumFin f + (countHit hit : Int)
  | 0, _, _ => rfl
  | n + 1, f, hit => by
    simp only [sumFin, countHit, sumFin_add_ite]
    cases hit (Fin.last n) <;> simp <;> omega

private lemma sumFin_sub_ite : {n : Nat} → (f : Fin n → Int) → (hit : Fin n → Bool) →
    sumFin (fun i => if hit i then f i - 1 else f i) = sumFin f - (countHit hit : Int)
  | 0, _, _ => rfl
  | n + 1, f, hit => by
    simp only [sumFin, countHit, sumFin_sub_ite]
    cases hit (Fin.last n) <;> simp <;> omega

private lemma sumStrictPairs_zero : {n : Nat} → sumStrictPairs (fun (_ _ : Fin n) => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [sumStrictPairs, sumStrictPairs_zero, sumFin_zero]
    rfl

private lemma sumStrictPairs_congr : {n : Nat} → {M N : Fin n → Fin n → Int} →
    (∀ i j, i.val < j.val → M i j = N i j) → sumStrictPairs M = sumStrictPairs N
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [sumStrictPairs]
    rw [sumStrictPairs_congr (fun i j hij => h i.castSucc j.castSucc hij)]
    rw [sumFin_congr (fun i => h i.castSucc (Fin.last n) i.isLt)]

private lemma sumStrictPairs_sub : {n : Nat} → (M N : Fin n → Fin n → Int) →
    sumStrictPairs (fun i j => M i j - N i j) = sumStrictPairs M - sumStrictPairs N
  | 0, _, _ => rfl
  | n + 1, M, N => by
    simp only [sumStrictPairs, sumStrictPairs_sub, sumFin_sub]
    omega

private lemma two_mul_sumStrictPairs_hit : {n : Nat} → (hit : Fin n → Bool) →
    2 * sumStrictPairs (fun i j => if hit i && hit j then (1 : Int) else 0) =
      (countHit hit : Int) * ((countHit hit : Int) - 1)
  | 0, _ => by simp [sumStrictPairs, countHit]
  | n + 1, hit => by
    simp only [sumStrictPairs, countHit]
    have ih := two_mul_sumStrictPairs_hit (fun i : Fin n => hit i.castSucc)
    cases hlast : hit (Fin.last n)
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, sumFin_zero, add_zero]
      exact ih
    · simp only [Bool.and_true, ↓reduceIte, sumFin_ite_one, Nat.cast_add, Nat.cast_one]
      rw [mul_add, ih]
      ring

private lemma two_mul_sumStrictPairs_offDiag_one (n : Nat) :
    2 * sumStrictPairs (fun i j : Fin n => if i = j then (0 : Int) else 1) =
      (n : Int) * ((n : Int) - 1) := by
  have hEq : sumStrictPairs (fun i j : Fin n => if i = j then (0 : Int) else 1) =
      sumStrictPairs (fun (_ _ : Fin n) => if true && true then (1 : Int) else 0) := by
    apply sumStrictPairs_congr
    intro i j hij
    have hne : i ≠ j := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
    simp [hne]
  rw [hEq, two_mul_sumStrictPairs_hit (fun _ : Fin n => true), countHit_true]

private lemma part1 (P : SncLogSurface) (h : isEllipticCuspCompactification P) :
    logC2 P = P.c2 ∧
    logC1Sq P = P.kSq - sumFin P.selfInt ∧
    (logBMYDeficit P = 0 ↔ 3 * P.c2 = P.kSq - sumFin P.selfInt) := by
  rcases h with ⟨hE, hP⟩
  have hSumE : sumFin (compEuler2gMinus2 P) = 0 := by
    rw [sumFin_congr hE, sumFin_zero]
  have hSumP : sumStrictPairs P.pairInt = 0 := by
    rw [sumStrictPairs_congr (fun i j _ => hP i j), sumStrictPairs_zero]
  have hKDot : sumFin P.kDot = -sumFin P.selfInt := by
    have hneg : ∀ i, P.kDot i = -P.selfInt i := by
      intro i
      have hi := hE i
      unfold compEuler2gMinus2 at hi
      omega
    rw [sumFin_congr hneg, sumFin_neg]
  have hc2 : logC2 P = P.c2 := by
    unfold logC2
    rw [hSumE, hSumP]
    omega
  have hc1 : logC1Sq P = P.kSq - sumFin P.selfInt := by
    unfold logC1Sq kDotD dSq
    rw [hKDot, hSumP]
    omega
  refine ⟨hc2, hc1, ?_⟩
  unfold logBMYDeficit
  rw [hc2, hc1]
  omega

private lemma part2 (P : SncLogSurface) (hit : Fin P.numComp → Bool)
    (hpair : ∀ i j, i ≠ j → hit i = true → hit j = true → 1 ≤ P.pairInt i j) :
    logC1Sq (blowUpLog P hit hpair) = logC1Sq P - ((countHit hit : Int) - 2) ^ 2 ∧
    2 * logC2 (blowUpLog P hit hpair) =
      2 * logC2 P - ((countHit hit : Int) - 1) * ((countHit hit : Int) - 2) ∧
    (countHit hit ≤ 2 →
      logBMYDeficit P ≤ logBMYDeficit (blowUpLog P hit hpair) ∧
      (logBMYDeficit (blowUpLog P hit hpair) = logBMYDeficit P ↔ countHit hit = 2)) := by
  have hkDot : kDotD (blowUpLog P hit hpair) = kDotD P + (countHit hit : Int) - 1 := by
    unfold kDotD blowUpLog
    simp only [sumFin, Fin.lastCases_castSucc, Fin.lastCases_last, sumFin_add_ite]
    omega
  have hSelf : sumFin (blowUpLog P hit hpair).selfInt =
      sumFin P.selfInt - (countHit hit : Int) - 1 := by
    unfold blowUpLog
    simp only [sumFin, Fin.lastCases_castSucc, Fin.lastCases_last, sumFin_sub_ite]
    omega
  have hEuler : sumFin (compEuler2gMinus2 (blowUpLog P hit hpair)) =
      sumFin (compEuler2gMinus2 P) - 2 := by
    unfold compEuler2gMinus2 blowUpLog
    simp only [sumFin, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hcongr : sumFin (fun i : Fin P.numComp =>
        (if hit i then P.kDot i + 1 else P.kDot i) +
        (if hit i then P.selfInt i - 1 else P.selfInt i)) =
        sumFin (fun i : Fin P.numComp => P.kDot i + P.selfInt i) := by
      apply sumFin_congr
      intro i
      cases hit i <;> simp <;> omega
    rw [hcongr]
    omega
  have hPairs : 2 * sumStrictPairs (blowUpLog P hit hpair).pairInt =
      2 * sumStrictPairs P.pairInt - (countHit hit : Int) * ((countHit hit : Int) - 1) +
        2 * (countHit hit : Int) := by
    change 2 * sumStrictPairs (blowUpLogPairInt P hit) = _
    simp only [sumStrictPairs]
    have h1 : sumStrictPairs (fun i j : Fin P.numComp =>
          blowUpLogPairInt P hit i.castSucc j.castSucc) =
        sumStrictPairs (fun i j : Fin P.numComp =>
          P.pairInt i j - (if hit i && hit j then (1 : Int) else 0)) := by
      apply sumStrictPairs_congr
      intro i j hij
      have hne : i.castSucc ≠ j.castSucc := fun h =>
        Nat.ne_of_lt hij (congrArg (@Fin.val (P.numComp + 1)) h)
      unfold blowUpLogPairInt
      simp only [hne, ↓reduceIte, Fin.lastCases_castSucc]
      cases hit i && hit j <;> simp
    have h2 : sumFin (fun i : Fin P.numComp =>
          blowUpLogPairInt P hit i.castSucc (Fin.last P.numComp)) =
        (countHit hit : Int) := by
      rw [← sumFin_ite_one hit]
      apply sumFin_congr
      intro i
      have hne : i.castSucc ≠ Fin.last P.numComp :=
        fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
      unfold blowUpLogPairInt
      simp only [hne, ↓reduceIte, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [h1, h2, sumStrictPairs_sub, mul_add, mul_sub, two_mul_sumStrictPairs_hit hit]
  have hc1 : logC1Sq (blowUpLog P hit hpair) = logC1Sq P - ((countHit hit : Int) - 2) ^ 2 := by
    unfold logC1Sq dSq
    have hkSq : (blowUpLog P hit hpair).kSq = P.kSq - 1 := rfl
    rw [hkSq, hkDot, hSelf, hPairs]
    ring
  have hc2 : 2 * logC2 (blowUpLog P hit hpair) =
      2 * logC2 P - ((countHit hit : Int) - 1) * ((countHit hit : Int) - 2) := by
    unfold logC2
    have hc2v : (blowUpLog P hit hpair).c2 = P.c2 + 1 := rfl
    rw [mul_add, hc2v, hEuler, hPairs]
    ring
  refine ⟨hc1, hc2, ?_⟩
  intro hle
  have hcases : countHit hit = 0 ∨ countHit hit = 1 ∨ countHit hit = 2 := by omega
  unfold logBMYDeficit
  rcases hcases with h | h | h <;> rw [h] at hc1 hc2 <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hc1 hc2 <;> omega

private lemma part3 (d : Nat) :
    logC1Sq (p2Lines d) = ((d : Int) - 3) ^ 2 ∧
    2 * logC2 (p2Lines d) = ((d : Int) - 2) * ((d : Int) - 3) ∧
    2 * logBMYDeficit (p2Lines d) = (d : Int) * ((d : Int) - 3) ∧
    (3 ≤ d → 0 ≤ logBMYDeficit (p2Lines d) ∧ (logBMYDeficit (p2Lines d) = 0 ↔ d = 3)) := by
  have hkDot : kDotD (p2Lines d) = (d : Int) * (-3) := sumFin_const (-3)
  have hSelf : sumFin (p2Lines d).selfInt = (d : Int) * 1 := sumFin_const 1
  have hEuler : sumFin (compEuler2gMinus2 (p2Lines d)) = (d : Int) * (-2) := by
    change sumFin (fun _ : Fin d => (-2 : Int)) = _
    rw [sumFin_const]
  have hPairs : 2 * sumStrictPairs (p2Lines d).pairInt = (d : Int) * ((d : Int) - 1) :=
    two_mul_sumStrictPairs_offDiag_one d
  have hc1 : logC1Sq (p2Lines d) = ((d : Int) - 3) ^ 2 := by
    unfold logC1Sq dSq
    have hk : (p2Lines d).kSq = 9 := rfl
    rw [hk, hkDot, hSelf, hPairs]
    ring
  have hc2 : 2 * logC2 (p2Lines d) = ((d : Int) - 2) * ((d : Int) - 3) := by
    unfold logC2
    have he : (p2Lines d).c2 = 3 := rfl
    rw [mul_add, he, hEuler, hPairs]
    ring
  have hdef : 2 * logBMYDeficit (p2Lines d) = (d : Int) * ((d : Int) - 3) := by
    unfold logBMYDeficit
    rw [mul_sub, mul_left_comm (2 : Int) 3, hc2, hc1]
    ring
  refine ⟨hc1, hc2, hdef, ?_⟩
  intro hd
  have hnonneg : 0 ≤ (d : Int) * ((d : Int) - 3) := by
    apply Int.mul_nonneg <;> omega
  refine ⟨by omega, ?_⟩
  constructor
  · intro hz
    have hmul : (d : Int) * ((d : Int) - 3) = 0 := by omega
    rcases Int.mul_eq_zero.mp hmul with h0 | h3 <;> omega
  · intro hd3
    subst hd3
    omega

private lemma part4 :
    isEllipticCuspCompactification hirzebruchHolzapfel ∧
    logC1Sq hirzebruchHolzapfel = 3 ∧
    logC2 hirzebruchHolzapfel = 1 ∧
    logBMYDeficit hirzebruchHolzapfel = 0 ∧
    ∀ m : Nat, 1 ≤ m →
      isEllipticCuspCompactification (hirzebruchHolzapfelCover m) ∧
      logC1Sq (hirzebruchHolzapfelCover m) = 3 * (m : Int) ∧
      logC2 (hirzebruchHolzapfelCover m) = (m : Int) ∧
      0 < logC1Sq (hirzebruchHolzapfelCover m) ∧
      logBMYDeficit (hirzebruchHolzapfelCover m) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i; revert i; decide
    · intro i j; revert i j; decide
  · decide
  · decide
  · decide
  · intro m hm
    have hell : isEllipticCuspCompactification (hirzebruchHolzapfelCover m) :=
      ⟨fun _ => rfl, fun _ _ => rfl⟩
    have hp1 := part1 (hirzebruchHolzapfelCover m) hell
    have hself : sumFin (hirzebruchHolzapfelCover m).selfInt = -4 * (m : Int) := by
      change sumFin (fun _ : Fin (4 * m) => (-1 : Int)) = _
      rw [sumFin_const]
      push_cast
      ring
    have hc2 : logC2 (hirzebruchHolzapfelCover m) = (m : Int) := hp1.1
    have hc1 : logC1Sq (hirzebruchHolzapfelCover m) = 3 * (m : Int) := by
      rw [hp1.2.1]
      change -(m : Int) - sumFin (hirzebruchHolzapfelCover m).selfInt = 3 * (m : Int)
      rw [hself]
      ring
    refine ⟨hell, hc1, hc2, by omega, ?_⟩
    unfold logBMYDeficit
    rw [hc1, hc2]
    ring

private lemma part5 :
    logC1Sq hirzebruchA3 = 5 ∧
    logC2 hirzebruchA3 = 2 ∧
    logBMYDeficit hirzebruchA3 = 1 := by
  exact ⟨by decide, by decide, by decide⟩

end OMA.S_mo_464184_Proof

theorem OMA.solution : type_of% @OMA.S_mo_464184.main :=
  ⟨OMA.S_mo_464184_Proof.part1,
   OMA.S_mo_464184_Proof.part2,
   OMA.S_mo_464184_Proof.part3,
   OMA.S_mo_464184_Proof.part4,
   OMA.S_mo_464184_Proof.part5⟩
