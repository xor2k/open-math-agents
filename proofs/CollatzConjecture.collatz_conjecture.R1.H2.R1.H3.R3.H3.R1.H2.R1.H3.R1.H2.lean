import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H2`
-/

namespace OMA.H2Proof

open CollatzConjecture

def affineIter : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a, b)
  | t + 1, a, b =>
    if a % 2 = 1 then (a, b)
    else if b % 2 = 0 then affineIter t (a / 2) (b / 2)
    else affineIter t (3 * a) (3 * b + 1)

lemma affineIter_sound (q : ℕ) : ∀ (t a b : ℕ),
    ∃ i : ℕ, collatzStep^[i] (a * q + b) =
      (affineIter t a b).1 * q + (affineIter t a b).2
  | 0, _, _ => ⟨0, rfl⟩
  | t + 1, a, b => by
    unfold affineIter
    by_cases ha : a % 2 = 1
    · simp only [ha, ↓reduceIte]
      exact ⟨0, rfl⟩
    · simp only [ha, ↓reduceIte]
      have hA : a = 2 * (a / 2) := by omega
      have hAq : a * q = 2 * (a / 2 * q) := by
        conv_lhs => rw [hA]
        rw [Nat.mul_assoc]
      by_cases hb : b % 2 = 0
      · simp only [hb, ↓reduceIte]
        obtain ⟨i, hi⟩ := affineIter_sound q t (a / 2) (b / 2)
        refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have hstep : collatzStep (a * q + b) = a / 2 * q + b / 2 := by
          unfold collatzStep
          have hB : b = 2 * (b / 2) := by omega
          have hsum : a * q + b = 2 * (a / 2 * q + b / 2) := by
            conv_lhs => rw [hAq, hB]
            rw [← Nat.mul_add]
          have hev : Even (a * q + b) := by
            rw [hsum, Nat.even_iff]; omega
          simp only [hev, ↓reduceIte]
          rw [hsum]; omega
        rw [hstep]
        exact hi
      · simp only [hb, ↓reduceIte]
        obtain ⟨i, hi⟩ := affineIter_sound q t (3 * a) (3 * b + 1)
        refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have hstep : collatzStep (a * q + b) = 3 * a * q + (3 * b + 1) := by
          unfold collatzStep
          have hB : b = 2 * (b / 2) + 1 := by omega
          have hsum : a * q + b = 2 * (a / 2 * q + b / 2) + 1 := by
            conv_lhs => rw [hAq, hB]
            rw [← Nat.add_assoc, ← Nat.mul_add]
          have hodd : ¬ Even (a * q + b) := by
            rw [hsum, Nat.even_iff]; omega
          simp only [hodd, ↓reduceIte]
          rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
        rw [hstep]
        exact hi

def affineElim (r : ℕ) : Bool :=
  let p := affineIter 13 8192 r
  decide (p.1 < 8192) && decide (p.1 * 109 + p.2 < 8192 * 109 + r)

lemma affineElim_sound {r q : ℕ} (hr : affineElim r = true) (hq : 109 ≤ q) :
    ∃ i : ℕ, collatzStep^[i] (8192 * q + r) < 8192 * q + r := by
  unfold affineElim at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with ⟨hp1, hp2⟩
  obtain ⟨i, hi⟩ := affineIter_sound q 13 8192 r
  refine ⟨i, ?_⟩
  rw [hi]
  have hd : q = 109 + (q - 109) := by omega
  have hmul : (affineIter 13 8192 r).1 * (q - 109) ≤ 8192 * (q - 109) :=
    Nat.mul_le_mul_right (q - 109) (Nat.le_of_lt hp1)
  calc (affineIter 13 8192 r).1 * q + (affineIter 13 8192 r).2
      = (affineIter 13 8192 r).1 * (109 + (q - 109)) + (affineIter 13 8192 r).2 := by
        conv_lhs => rw [hd]
    _ = ((affineIter 13 8192 r).1 * 109 + (affineIter 13 8192 r).2) +
          (affineIter 13 8192 r).1 * (q - 109) := by
        rw [Nat.mul_add]; omega
    _ < (8192 * 109 + r) + 8192 * (q - 109) := by omega
    _ = 8192 * (109 + (q - 109)) + r := by rw [Nat.mul_add]; omega
    _ = 8192 * q + r := by rw [← hd]

def dropsBelow (orig cur fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if cur % 2 == 0 then
      let nxt := cur / 2
      if nxt < orig then true else dropsBelow orig nxt fuel
    else
      dropsBelow orig ((3 * cur + 1) / 2) fuel

lemma dropsBelow_sound : ∀ (fuel orig cur : ℕ),
    dropsBelow orig cur fuel = true → ∃ i : ℕ, collatzStep^[i] cur < orig
  | 0, _, _, h => by simp [dropsBelow] at h
  | fuel + 1, orig, cur, h => by
    unfold dropsBelow at h
    by_cases hev : cur % 2 = 0
    · have hev_bool : (cur % 2 == 0) = true := beq_iff_eq.mpr hev
      simp only [hev_bool, ↓reduceIte] at h
      have hcol : collatzStep cur = cur / 2 := by
        unfold collatzStep
        have : Even cur := Nat.even_iff.mpr hev
        simp [this]
      by_cases hlt : cur / 2 < orig
      · exact ⟨1, by simp [hcol, hlt]⟩
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨i, hi⟩ := dropsBelow_sound fuel orig (cur / 2) h
        refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply, hcol]
        exact hi
    · have hev_bool : (cur % 2 == 0) = false := beq_false_of_ne hev
      simp only [hev_bool] at h
      have hcol1 : collatzStep cur = 3 * cur + 1 := by
        unfold collatzStep
        have : ¬ Even cur := by rw [Nat.even_iff]; exact hev
        simp [this]
      have hcol2 : collatzStep (3 * cur + 1) = (3 * cur + 1) / 2 := by
        unfold collatzStep
        have : Even (3 * cur + 1) := by rw [Nat.even_iff]; omega
        simp [this]
      obtain ⟨i, hi⟩ := dropsBelow_sound fuel orig ((3 * cur + 1) / 2) h
      refine ⟨i + 2, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hcol1, hcol2]
      exact hi

def checkQ (r q count : ℕ) : Bool :=
  match count with
  | 0 => true
  | count + 1 =>
    let n := 8192 * q + r
    if n < 900000 || 1200000 ≤ n || dropsBelow n n 370 then
      checkQ r (q + 1) count
    else false

lemma checkQ_sound : ∀ (count r q0 : ℕ),
    checkQ r q0 count = true →
    ∀ j < count, 900000 ≤ 8192 * (q0 + j) + r → 8192 * (q0 + j) + r < 1200000 →
    ∃ i : ℕ, collatzStep^[i] (8192 * (q0 + j) + r) < 8192 * (q0 + j) + r
  | 0, _, _, _, j, hj, _, _ => by omega
  | count + 1, r, q0, h, j, hj, hlo, hhi => by
    unfold checkQ at h
    dsimp only at h
    split at h
    · rename_i hcond
      cases j with
      | zero =>
        simp only [Nat.add_zero] at hlo hhi ⊢
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with (h1 | h2) | h3
        · omega
        · omega
        · exact dropsBelow_sound 370 (8192 * q0 + r) (8192 * q0 + r) h3
      | succ j' =>
        have hrec := checkQ_sound count r (q0 + 1) h j' (by omega)
        have heq : q0 + (j' + 1) = q0 + 1 + j' := by omega
        rw [heq] at hlo hhi ⊢
        exact hrec hlo hhi
    · contradiction

def checkR (r0 count : ℕ) : Bool :=
  match count with
  | 0 => true
  | count + 1 =>
    if affineElim r0 || checkQ r0 109 38 then
      checkR (r0 + 1) count
    else false

lemma checkR_sound : ∀ (count r0 : ℕ),
    checkR r0 count = true →
    ∀ k < count, ∀ q, 109 ≤ q → q < 147 →
    900000 ≤ 8192 * q + (r0 + k) → 8192 * q + (r0 + k) < 1200000 →
    ∃ i : ℕ, collatzStep^[i] (8192 * q + (r0 + k)) < 8192 * q + (r0 + k)
  | 0, _, _, k, hk, _, _, _, _, _ => by omega
  | count + 1, r0, h, k, hk, q, hq1, hq2, hlo, hhi => by
    unfold checkR at h
    split at h
    · rename_i hcond
      cases k with
      | zero =>
        simp only [Nat.add_zero] at hlo hhi ⊢
        simp only [Bool.or_eq_true] at hcond
        rcases hcond with helim | hcq
        · exact affineElim_sound helim hq1
        · have hq := checkQ_sound 38 r0 109 hcq (q - 109) (by omega)
          have hadd : 109 + (q - 109) = q := by omega
          rw [hadd] at hq
          exact hq hlo hhi
      | succ k' =>
        have hrec := checkR_sound count (r0 + 1) h k' (by omega) q hq1 hq2
        have heq : r0 + (k' + 1) = r0 + 1 + k' := by omega
        rw [heq] at hlo hhi ⊢
        exact hrec hlo hhi
    · contradiction

lemma part0 : checkR 0 2048 = true := by decide +kernel
lemma part1 : checkR 2048 2048 = true := by decide +kernel
lemma part2 : checkR 4096 2048 = true := by decide +kernel
lemma part3 : checkR 6144 2048 = true := by decide +kernel

end OMA.H2Proof

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1.H2 := by
  intro n hlo hhi _
  let q := n / 8192
  let r := n % 8192
  have hdiv : 8192 * q + r = n := Nat.div_add_mod n 8192
  have hr : r < 8192 := Nat.mod_lt n (by omega)
  have hq1 : 109 ≤ q := by omega
  have hq2 : q < 147 := by omega
  rw [← hdiv] at hlo hhi ⊢
  by_cases h0 : r < 2048
  · have heq : r = 0 + r := by omega
    rw [heq] at hlo hhi ⊢
    exact OMA.H2Proof.checkR_sound 2048 0 OMA.H2Proof.part0 r h0 q hq1 hq2 hlo hhi
  · by_cases h1 : r < 4096
    · have heq : r = 2048 + (r - 2048) := by omega
      rw [heq] at hlo hhi ⊢
      exact OMA.H2Proof.checkR_sound 2048 2048 OMA.H2Proof.part1 (r - 2048) (by omega) q hq1 hq2 hlo hhi
    · by_cases h2 : r < 6144
      · have heq : r = 4096 + (r - 4096) := by omega
        rw [heq] at hlo hhi ⊢
        exact OMA.H2Proof.checkR_sound 2048 4096 OMA.H2Proof.part2 (r - 4096) (by omega) q hq1 hq2 hlo hhi
      · have heq : r = 6144 + (r - 6144) := by omega
        rw [heq] at hlo hhi ⊢
        exact OMA.H2Proof.checkR_sound 2048 6144 OMA.H2Proof.part3 (r - 6144) (by omega) q hq1 hq2 hlo hhi
