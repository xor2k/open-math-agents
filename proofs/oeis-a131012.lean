import OMAStatements.S_oeis_a131012

open OMA.S_oeis_a131012

namespace OMA.A131012

/-- A positive integer with leading decimal exponent `d` has value at least `b^d`
and less than `10 * b^d` when its digits are read in base `b ≥ 10`.
adapted from `digits_bound` in proofs/oeis-a131011.lean -/
private theorem digits_bound (m b : ℕ) (hm : 0 < m) (hb : 10 ≤ b) :
    b ^ Nat.log 10 m ≤ readDecimal b m ∧ readDecimal b m < 10 * b ^ Nat.log 10 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m < 10
    · unfold readDecimal
      rw [Nat.digits_of_lt 10 m (by omega) hs, Nat.log_of_lt hs]
      simpa [Nat.ofDigits] using (And.intro (show 1 ≤ m by omega) hs)
    · have hq : 0 < m / 10 := by omega
      obtain ⟨hl, hu⟩ := ih (m / 10) (by omega) hq
      have eqn : readDecimal b m = m % 10 + b * readDecimal b (m / 10) := by
        unfold readDecimal
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : m ≠ 0),
          Nat.ofDigits_cons]
      rw [eqn, Nat.log_of_one_lt_of_le (by decide : 1 < 10) (by omega : 10 ≤ m), pow_succ']
      have hl' := Nat.mul_le_mul_left b hl
      have hu' := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hu)
      rw [Nat.mul_succ] at hu'
      constructor
      · omega
      · rw [← Nat.mul_assoc, Nat.mul_comm 10 b, Nat.mul_assoc]
        omega

private theorem cube_bound (m : ℕ) (hm : 23 ≤ m) :
    10 ^ (Nat.log 10 m + 3) ≤ m ^ 3 := by
  let d := Nat.log 10 m
  change 10 ^ (d + 3) ≤ m ^ 3
  by_cases hd : d ≤ 1
  · calc
      10 ^ (d + 3) ≤ (10 : ℕ) ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (23 : ℕ) ^ 3 := by decide
      _ ≤ m ^ 3 := Nat.pow_le_pow_left hm _
  · calc
      10 ^ (d + 3) ≤ (10 : ℕ) ^ (d * 3) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = ((10 : ℕ) ^ d) ^ 3 := pow_mul 10 d 3
      _ ≤ m ^ 3 := Nat.pow_le_pow_left (Nat.pow_log_le_self 10 (by omega)) _

/-- A gap of at least three in the leading decimal exponents persists when the next entry is at least 23. -/
private theorem preserves_gap (m a b k : ℕ) (hm : 23 ≤ m) (ha : 10 ≤ a)
    (ha' : a < 10 ^ (k + 1)) (hb : 10 ^ (k + 3) ≤ b) :
    10 ≤ readDecimal a m ∧
      readDecimal a m < 10 ^ (Nat.log 10 m * (k + 1) + 1) ∧
      10 ^ (Nat.log 10 m * (k + 1) + 3) ≤ readDecimal m b := by
  let d := Nat.log 10 m
  obtain ⟨hl, hu⟩ := digits_bound m a (by omega) ha
  have hd : 1 ≤ d := Nat.le_log_of_pow_le (by decide) (by simpa using (show 10 ≤ m by omega))
  have hbpos : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hlog : k + 3 ≤ Nat.log 10 b := Nat.le_log_of_pow_le (by decide) hb
  change 10 ≤ readDecimal a m ∧
    readDecimal a m < 10 ^ (d * (k + 1) + 1) ∧
    10 ^ (d * (k + 1) + 3) ≤ readDecimal m b
  refine ⟨?_, ?_, ?_⟩
  · exact ha.trans ((show a ≤ a ^ d by
      simpa using Nat.pow_le_pow_right (by omega : 0 < a) hd).trans hl)
  · calc
      readDecimal a m < 10 * a ^ d := hu
      _ ≤ 10 * (10 ^ (k + 1)) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha'.le _)
      _ = 10 ^ (d * (k + 1) + 1) := by rw [← pow_mul, Nat.mul_comm d, pow_succ']
  · calc
      10 ^ (d * (k + 1) + 3) = (10 ^ d) ^ k * 10 ^ (d + 3) := by
        rw [← pow_mul, ← pow_add, Nat.mul_succ, Nat.add_assoc]
      _ ≤ m ^ k * m ^ 3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_log_le_self 10 (by omega)) _) (cube_bound m hm)
      _ = m ^ (k + 3) := (pow_add m k 3).symm
      _ ≤ m ^ Nat.log 10 b := Nat.pow_le_pow_right (by omega) hlog
      _ ≤ readDecimal m b := (digits_bound b m hbpos (by omega)).1

set_option maxRecDepth 10000 in
private theorem starting_gap :
    10 ≤ descendingLeft 12 ∧ descendingLeft 12 < 10 ^ (2 + 1) ∧
      10 ^ (2 + 3) ≤ descendingRight 12 := by
  decide +kernel

private theorem right_gt_left (n : ℕ) (hn : 12 ≤ n) :
    descendingLeft n < descendingRight n := by
  have gap : ∃ k : ℕ, 10 ≤ descendingLeft n ∧ descendingLeft n < 10 ^ (k + 1) ∧
      10 ^ (k + 3) ≤ descendingRight n := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨2, starting_gap⟩
    | succ n hn ih =>
      obtain ⟨k, ha, ha', hb⟩ := ih
      exact ⟨Nat.log 10 (n + 11) * (k + 1),
        preserves_gap (n + 11) (descendingLeft n) (descendingRight n) k (by omega) ha ha' hb⟩
  obtain ⟨k, _, hl, hr⟩ := gap
  exact hl.trans_le ((Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ))
    (show k + 1 ≤ k + 3 by omega)).trans hr)

end OMA.A131012

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131012.main) := by
  rintro ⟨N, hN⟩
  have h := sub_nonneg.mp (hN (max N 12) (le_max_left N 12))
  have hlt := OMA.A131012.right_gt_left (max N 12) (le_max_right N 12)
  exact (not_le_of_gt hlt) (by exact_mod_cast h)
