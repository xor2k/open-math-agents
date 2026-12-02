import OMAStatements.S_oeis_a339752
import Mathlib.Order.Monotone.Basic

namespace DecimalCoincidences

open OMA.S_oeis_a339752

private def before (d n : ℕ) : ℕ := cumulative d (n - 1)

private theorem before_succ (d n : ℕ) :
    before d (n + 1) = before d n + digitCount d n := by
  cases n with
  | zero => simp [before, digitCount, cumulative]
  | succ n => simp [before, cumulative]

private theorem before_mono (d : ℕ) : Monotone (before d) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [before_succ]
  omega

private def units (d q r : ℕ) : ℕ :=
  if d = r ∧ (q ≠ 0 ∨ r ≠ 0) then 1 else 0

private def partialUnits (d q r : ℕ) : ℕ :=
  if d < r ∧ (q ≠ 0 ∨ d ≠ 0) then 1 else 0

private theorem digitCount_block (d q r : ℕ) (hr : r < 10) :
    digitCount d (10 * q + r) = digitCount d q + units d q r := by
  by_cases hn : q ≠ 0 ∨ r ≠ 0
  · have h := Nat.digits_add 10 (by decide) r q hr (Or.symm hn)
    unfold digitCount units
    rw [add_comm (10 * q) r, h, List.count_cons]
    simp only [hn, and_true, beq_iff_eq, eq_comm (a := r) (b := d)]
  · have hq : q = 0 := by omega
    have hz : r = 0 := by omega
    simp [hq, hz, units, digitCount]

private theorem partialUnits_succ (d q r : ℕ) :
    partialUnits d q (r + 1) = partialUnits d q r + units d q r := by
  unfold partialUnits units
  split_ifs <;> omega

private theorem before_block (d q r : ℕ) (hr : r ≤ 10) :
    before d (10 * q + r) = before d (10 * q) + r * digitCount d q + partialUnits d q r := by
  induction r with
  | zero => simp [partialUnits]
  | succ r ih =>
    rw [← Nat.add_assoc, before_succ, ih (by omega), digitCount_block d q r (by omega),
      partialUnits_succ, Nat.succ_mul r (digitCount d q)]
    omega

/-- The first block has no units digit at zero. -/
private def leadingCorrection (d : ℕ) : ℕ := if d = 0 then 1 else 0

private theorem before_aligned (d : ℕ) (hd : d < 10) (q : ℕ) :
    before d (10 * q) = 10 * before d q + (q - leadingCorrection d) := by
  induction q with
  | zero => simp [before, cumulative]
  | succ q ih =>
    have h := before_block d q 10 (by decide)
    rw [← Nat.mul_succ, ih] at h
    rw [before_succ, h]
    unfold partialUnits leadingCorrection
    split_ifs <;> omega

/-- The digit count of one number and the cumulative count strictly before it. -/
private def decimalStats (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | fuel + 1, n =>
    let q := n / 10
    let r := n % 10
    let (digits, count) := decimalStats d fuel q
    (digits + units d q r,
      10 * count + (q - leadingCorrection d) + r * digits + partialUnits d q r)

private theorem decimalStats_correct (d : ℕ) (hd : d < 10) (fuel n : ℕ)
    (hn : n < 10 ^ fuel) :
    (decimalStats d fuel n).1 = digitCount d n ∧
      (decimalStats d fuel n).2 = before d n := by
  induction fuel generalizing n with
  | zero =>
    have h : n = 0 := by simpa using hn
    simp [h, decimalStats, digitCount, before, cumulative]
  | succ fuel ih =>
    have hr : n % 10 < 10 := Nat.mod_lt _ (by decide)
    have hq : n / 10 < 10 ^ fuel := by
      apply Nat.div_lt_of_lt_mul
      simpa only [pow_succ'] using hn
    obtain ⟨hc, hb⟩ := ih (n / 10) hq
    have hs : 10 * (n / 10) + n % 10 = n := by omega
    have hcount := digitCount_block d (n / 10) (n % 10) hr
    have hbefore := before_block d (n / 10) (n % 10) hr.le
    rw [hs] at hcount
    rw [before_aligned d hd, hs] at hbefore
    change (decimalStats d fuel (n / 10)).1 + units d (n / 10) (n % 10) = digitCount d n ∧
      10 * (decimalStats d fuel (n / 10)).2 + (n / 10 - leadingCorrection d) +
        n % 10 * (decimalStats d fuel (n / 10)).1 + partialUnits d (n / 10) (n % 10) = before d n
    exact ⟨by rw [hc, hcount], by rw [hc, hb, hbefore]⟩

/-- The prior count at the left endpoint is a lower bound throughout the interval. -/
private def intervalCheck (d margin : ℕ) (fuel a b : ℕ) : Bool :=
  if b + margin ≤ (decimalStats d 14 a).2 then true
  else
    match fuel with
    | 0 => false
    | fuel + 1 =>
      let mid := (a + b) / 2
      intervalCheck d margin fuel a mid && intervalCheck d margin fuel (mid + 1) b
termination_by structural fuel

private theorem intervalCheck_sound (d margin fuel a b n : ℕ)
    (hd : d < 10) (hn : n < 10 ^ 14) (ha : a ≤ n) (hb : n ≤ b)
    (h : intervalCheck d margin fuel a b = true) : n + margin ≤ before d n := by
  have within (a b : ℕ) (ha : a ≤ n) (hb : n ≤ b)
      (h : b + margin ≤ (decimalStats d 14 a).2) : n + margin ≤ before d n := by
    rw [(decimalStats_correct d hd 14 a (ha.trans_lt hn)).2] at h
    exact (Nat.add_le_add_right hb margin).trans (h.trans (before_mono d ha))
  induction fuel generalizing a b with
  | zero =>
    rw [intervalCheck] at h
    split at h
    · exact within a b ha hb ‹_›
    · contradiction
  | succ fuel ih =>
    rw [intervalCheck] at h
    split at h
    · exact within a b ha hb ‹_›
    · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      by_cases hm : n ≤ (a + b) / 2
      · exact ih a _ ha hm hl
      · exact ih _ b (by omega) hb hr

private theorem certificates :
    (List.range 10).all (fun d =>
      intervalCheck d 0 44 100559404367 9999999999999 &&
        intervalCheck d 1 6 10000000000000 99999999999999) = true := by
  decide +kernel

private theorem certificate_for_digit {d : ℕ} (hd : d < 10) :
    intervalCheck d 0 44 100559404367 9999999999999 = true ∧
      intervalCheck d 1 6 10000000000000 99999999999999 = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp certificates d (List.mem_range.mpr hd))

/-- Once the count before a prefix exceeds that prefix, its ten extensions
inherit a strict excess. -/
private theorem before_gt_of_large (d : ℕ) (hd : d < 10) (n : ℕ)
    (hn : 10000000000000 ≤ n) : n + 1 ≤ before d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 100000000000000
    · exact intervalCheck_sound d 1 6 _ _ n hd h hn (by omega) (certificate_for_digit hd).2
    · have hq : 10000000000000 ≤ n / 10 := by omega
      have hprev := ih (n / 10) (by omega) hq
      have ha := before_mono d (show 10 * (n / 10) ≤ n by omega)
      rw [before_aligned d hd] at ha
      omega

private theorem before_ge_of_after (d n : ℕ) (hd : d < 10) (hn : 100559404366 < n) :
    n ≤ before d n := by
  by_cases h : 10000000000000 ≤ n
  · have := before_gt_of_large d hd n h
    omega
  · have hn' : n < 100000000000000 := by omega
    simpa using
      intervalCheck_sound d 0 44 _ _ n hd hn' hn (by omega) (certificate_for_digit hd).1

end DecimalCoincidences

open DecimalCoincidences OMA.S_oeis_a339752 in
theorem OMA.solution : type_of% @OMA.S_oeis_a339752.main := by
  constructor
  · change Coincidence 100559404366
    refine ⟨by decide, 0, by decide, ?_, ?_⟩
    · change before 0 100559404366 < 100559404366
      rw [← (decimalStats_correct 0 (by decide) 14 _ (by decide)).2]
      decide +kernel
    · change 100559404366 ≤ before 0 100559404367
      rw [← (decimalStats_correct 0 (by decide) 14 _ (by decide)).2]
      decide +kernel
  · intro n hn
    change Coincidence n at hn
    obtain ⟨_, d, hd, hlt, _⟩ := hn
    exact le_of_not_gt fun h => (Nat.not_lt_of_ge (before_ge_of_after d n hd h)) hlt
