import OMAReductions.R_oeis_a048799_R1
import Mathlib

open Finset

-- adapted from `succ_le_two_pow` in proofs/oeis-a352834.lean
private theorem succ_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    omega

-- adapted from `prime_power_bound` in proofs/oeis-a352834.lean
private theorem prime_power_bound {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e + 1) ^ 4 ≤ (if p < 16 then 256 else 1) * p ^ e := by
  split_ifs with h
  · have he : e + 1 ≤ 4 * 2 ^ (e / 4) := by
      have := succ_le_two_pow (e / 4)
      omega
    have hpow : 2 ^ (e / 4 * 4) ≤ p ^ e :=
      (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc
      (e + 1) ^ 4 ≤ (4 * 2 ^ (e / 4)) ^ 4 := Nat.pow_le_pow_left he _
      _ = 256 * 2 ^ (e / 4 * 4) := by norm_num [mul_pow, pow_mul]
      _ ≤ 256 * p ^ e := Nat.mul_le_mul_left _ hpow
  · simp only [one_mul]
    calc
      (e + 1) ^ 4 ≤ (2 ^ e) ^ 4 := Nat.pow_le_pow_left (succ_le_two_pow e) _
      _ = 16 ^ e := by rw [← pow_mul, mul_comm e 4, pow_mul]; norm_num
      _ ≤ p ^ e := Nat.pow_le_pow_left (by omega) _

-- adapted from `divisors_pow_bound` in proofs/oeis-a352834.lean
private theorem divisors_pow_bound {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card ^ 4 ≤ 256 ^ 16 * m := by
  have hsmall : (∏ p ∈ m.primeFactors, if p < 16 then (256 : ℕ) else 1) ≤ 256 ^ 16 := by
    rw [← Finset.prod_filter]
    calc
      (∏ _p ∈ m.primeFactors.filter (· < 16), (256 : ℕ)) ≤
          ∏ _p ∈ Finset.range 16, (256 : ℕ) :=
        Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => Finset.mem_range.mpr
          (Finset.mem_filter.mp hp).2) (by simp)
      _ = 256 ^ 16 := by simp
  calc
    m.divisors.card ^ 4 = ∏ p ∈ m.primeFactors, (m.factorization p + 1) ^ 4 := by
      rw [Nat.card_divisors hm, Finset.prod_pow]
    _ ≤ ∏ p ∈ m.primeFactors, (if p < 16 then 256 else 1) * p ^ m.factorization p :=
      Finset.prod_le_prod' fun p hp =>
        prime_power_bound (Nat.prime_of_mem_primeFactors hp).two_le _
    _ ≤ 256 ^ 16 * m := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm]
      exact Nat.mul_le_mul_right m hsmall

private lemma factorial_growth {k j : ℕ} (hk : 32 ≤ k) (hj : 3 * k ≤ j) :
    (40 * k * (2 * k).factorial) ^ 4 * 256 ^ 16 ≤ (j + 1).factorial ^ 3 := by
  let A := (2 * k).factorial
  let b := 2 * k + 1
  have hA : A ≤ b ^ (2 * k) :=
    (Nat.factorial_le_pow (2 * k)).trans (Nat.pow_le_pow_left (by dsimp [b]; omega) _)
  have hM : A * b ^ k ≤ (j + 1).factorial :=
    Nat.factorial_mul_pow_le_factorial.trans (Nat.factorial_le (by omega))
  have hb : 65 ≤ b := by dsimp [b]; omega
  have hsize : 40 * k ≤ b ^ 2 := by
    dsimp [b]
    nlinarith [Nat.mul_le_mul_left k hk]
  have hcoef : (40 * k) ^ 4 * 256 ^ 16 ≤ b ^ k := by
    calc
      (40 * k) ^ 4 * 256 ^ 16 ≤ (b ^ 2) ^ 4 * b ^ 24 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hsize _)
          ((by norm_num : (256 : ℕ) ^ 16 ≤ 65 ^ 24).trans (Nat.pow_le_pow_left hb _))
      _ = b ^ 32 := by rw [← pow_mul, ← pow_add]
      _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
  calc
    (40 * k * A) ^ 4 * 256 ^ 16 = A ^ 3 * (A * ((40 * k) ^ 4 * 256 ^ 16)) := by ring
    _ ≤ A ^ 3 * (b ^ (2 * k) * b ^ k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hA hcoef)
    _ = (A * b ^ k) ^ 3 := by rw [mul_pow, ← pow_mul, ← pow_add, mul_comm k 3]; congr 2; omega
    _ ≤ (j + 1).factorial ^ 3 := Nat.pow_le_pow_left hM _

theorem OMA.solution : OMA.R_oeis_a048799_R1.H2 := by
  refine ⟨32, ?_⟩
  intro k hk
  let f (j : ℕ) : ℝ :=
    (((j + 1).factorial.divisors.card - j.factorial.divisors.card : ℕ) : ℝ) /
      (j + 1).factorial
  change ((2 * k).factorial : ℝ) * ∑ j ∈ Ico (3 * k) (8 * k), f j ≤ 1 / 8
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hterm (j : ℕ) (hj : 3 * k ≤ j) :
      ((2 * k).factorial : ℝ) * f j ≤ 1 / (40 * (k : ℝ)) := by
    let M := (j + 1).factorial
    let D := M.divisors.card - j.factorial.divisors.card
    let B := 40 * k * (2 * k).factorial
    have hD : D ^ 4 ≤ 256 ^ 16 * M :=
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans
        (divisors_pow_bound (Nat.factorial_ne_zero _))
    have hBD : B * D ≤ M := by
      apply (Nat.pow_le_pow_iff_left (n := 4) (by decide)).mp
      calc
        (B * D) ^ 4 = B ^ 4 * D ^ 4 := mul_pow _ _ _
        _ ≤ B ^ 4 * (256 ^ 16 * M) := Nat.mul_le_mul_left _ hD
        _ = (B ^ 4 * 256 ^ 16) * M := by rw [mul_assoc]
        _ ≤ M ^ 3 * M := Nat.mul_le_mul_right _ (factorial_growth hk hj)
        _ = M ^ 4 := (pow_succ M 3).symm
    have hreal : (B : ℝ) * (D : ℝ) ≤ (M : ℝ) := by exact_mod_cast hBD
    have hM : (0 : ℝ) < M := by exact_mod_cast Nat.factorial_pos (j + 1)
    change ((2 * k).factorial : ℝ) * ((D : ℝ) / (M : ℝ)) ≤ _
    rw [← mul_div_assoc, div_le_div_iff₀ hM (by positivity)]
    calc
      ((2 * k).factorial : ℝ) * (D : ℝ) * (40 * (k : ℝ)) =
          (B : ℝ) * (D : ℝ) := by dsimp [B]; push_cast; ring
      _ ≤ 1 * (M : ℝ) := by simpa only [one_mul] using hreal
  rw [mul_sum]
  calc
    _ ≤ ∑ _j ∈ Ico (3 * k) (8 * k), (1 : ℝ) / (40 * (k : ℝ)) :=
      sum_le_sum fun j hj => hterm j (mem_Ico.mp hj).1
    _ = 1 / 8 := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 8 * k - 3 * k = 5 * k by omega]
      push_cast
      field_simp
      ring
