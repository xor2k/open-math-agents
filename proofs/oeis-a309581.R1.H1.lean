import OMAReductions.R_oeis_a309581_R1
import Mathlib

/-!
For a prime `p ≡ 3 (mod 8)`, Frobenius interchanges the roots
`a = 1 + √2` and `b = 1 - √2` of the Pell recurrence.
Thus `a^(p+1) = ab = -1`. Every zero index is even, and the order of
`a^2` is the spacing between successive zeros and half the fundamental period.
-/

namespace OMA.A309581

open OMA.S_oeis_a309581

private lemma pell_power {K : Type*} [Field K] {a b : K}
    (hsum : a + b = 2) (hprod : a * b = -1) (n : ℕ) :
    a ^ n = (pell (n + 1) : K) - b * (pell n : K) := by
  induction n with
  | zero => simp [pell]
  | succ n ih =>
    have hrec : pell (n + 2) = 2 * pell (n + 1) + pell n := rfl
    rw [pow_succ, ih, hrec]
    push_cast
    linear_combination (pell (n + 1) : K) * hsum - (pell n : K) * hprod

private lemma zero_and_period_indices {K : Type*} [Field K] {a b : K} {q : ℕ}
    (hq : 0 < q) (hsum : a + b = 2) (hprod : a * b = -1) (hab : a ≠ b)
    (hneg : (-1 : K) ≠ 1) (hnorm : a ^ (4 * q) = -1) :
    ∃ d : ℕ, 0 < d ∧
      (∀ n, (pell n : K) = 0 ↔ d ∣ n) ∧
      (∀ n, (pell n : K) = 0 ∧ (pell (n + 1) : K) = 1 ↔ 2 * d ∣ n) := by
  let d := orderOf (a ^ 2)
  have hsq : (a ^ 2) ^ (2 * q) = -1 := by
    rw [← pow_mul, show 2 * (2 * q) = 4 * q by ring, hnorm]
  have hfin : IsOfFinOrder (a ^ 2) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2 * q * 2, by omega, by rw [pow_mul, hsq]; simp⟩
  have hd : 0 < d := orderOf_pos_iff.mpr hfin
  have ha : a ≠ 0 := by
    intro e
    simp [e] at hprod
  have hpair (n : ℕ) : (pell n : K) = 0 ↔ a ^ n = b ^ n := by
    rw [pell_power hsum hprod n,
      pell_power (by rw [add_comm]; exact hsum) (by rw [mul_comm]; exact hprod) n]
    constructor
    · intro h
      rw [h, mul_zero, mul_zero]
    · intro h
      have hm : (a - b) * (pell n : K) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hab)
  have hsign (n : ℕ) : a ^ n = b ^ n ↔ (a ^ 2) ^ n = (-1 : K) ^ n := by
    have hmul : a ^ n * b ^ n = (-1 : K) ^ n := by rw [← mul_pow, hprod]
    constructor
    · intro h
      rw [← h, ← mul_pow, ← pow_two] at hmul
      exact hmul
    · intro h
      apply mul_left_cancel₀ (pow_ne_zero n ha)
      rw [← mul_pow, ← pow_two, h, hmul]
  have heven (n : ℕ) (h : (a ^ 2) ^ n = (-1 : K) ^ n) : Even n := by
    apply (neg_one_pow_eq_one_iff_even hneg).mp
    calc
      (-1 : K) ^ n = ((a ^ 2) ^ (2 * q)) ^ n := by rw [hsq]
      _ = ((a ^ 2) ^ n) ^ (2 * q) := pow_right_comm _ _ _
      _ = 1 := by
        rw [h, ← pow_mul]
        exact Even.neg_one_pow ⟨n * q, by ring⟩
  have hzero (n : ℕ) : (pell n : K) = 0 ↔ d ∣ n := by
    rw [hpair, hsign, orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro h
      simpa only [(heven n h).neg_one_pow] using h
    · intro h
      have he : Even n := by
        apply (neg_one_pow_eq_one_iff_even hneg).mp
        rw [← hsq, pow_right_comm, h, one_pow]
      rw [h, he.neg_one_pow]
  refine ⟨d, hd, hzero, fun n => ?_⟩
  constructor
  · rintro ⟨hz, hnext⟩
    obtain ⟨k, hk⟩ := heven n ((hsign n).mp ((hpair n).mp hz))
    have hn : n = 2 * k := by omega
    have h : a ^ n = 1 := by rw [pell_power hsum hprod, hz, hnext, mul_zero, sub_zero]
    have hk' : d ∣ k := orderOf_dvd_iff_pow_eq_one.mpr (by rwa [← pow_mul, ← hn])
    rw [hn]
    exact Nat.mul_dvd_mul_left 2 hk'
  · rintro ⟨k, rfl⟩
    have hz : (pell (2 * d * k) : K) = 0 := (hzero _).mpr ⟨2 * k, by ring⟩
    have h : a ^ (2 * d * k) = 1 := by
      rw [pow_mul, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [pell_power hsum hprod, hz, mul_zero, sub_zero] at h
    exact ⟨hz, h⟩

private lemma pell_roots (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) :
    ∃ a b : AlgebraicClosure (ZMod p),
      a + b = 2 ∧ a * b = -1 ∧ a ≠ b ∧ a ^ (p + 1) = -1 := by
  let K := AlgebraicClosure (ZMod p)
  have hp2 : p ≠ 2 := by omega
  have htwo : (2 : K) ≠ 0 := by
    rw [ne_eq, ← Nat.cast_two, CharP.cast_eq_zero_iff K p]
    exact fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by decide : 0 < 2)
  have hr0 : r ≠ 0 := by
    intro h
    apply htwo
    simpa [h] using hr.symm
  have heuler : (2 : ZMod p) ^ (p / 2) = -1 := by
    have hleg := legendreSym.eq_pow p 2
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight] at hleg
    have hodd : p % 2 ≠ 0 := by omega
    simpa [hp, hodd] using hleg.symm
  have heulerK : (2 : K) ^ (p / 2) = -1 := by
    simpa only [map_pow, map_ofNat, map_neg, map_one] using
      congrArg (algebraMap (ZMod p) K) heuler
  have hroot : r ^ p = -r := by
    have hodd : p = 2 * (p / 2) + 1 := by omega
    calc
      r ^ p = r ^ (2 * (p / 2) + 1) := congrArg (r ^ ·) hodd
      _ = -r := by rw [pow_succ, pow_mul, hr, heulerK, neg_one_mul]
  have hprod : (1 + r) * (1 - r) = -1 := by linear_combination -hr
  refine ⟨1 + r, 1 - r, by ring, hprod, ?_, ?_⟩
  · intro h
    have he : (2 : K) * r = 0 := by linear_combination h
    exact hr0 ((mul_eq_zero.mp he).resolve_left htwo)
  · rw [pow_succ, add_pow_char, one_pow, hroot, ← sub_eq_add_neg, mul_comm, hprod]

end OMA.A309581

open OMA.S_oeis_a309581 in
theorem OMA.solution : OMA.R_oeis_a309581_R1.H1 := by
  intro p hprime hp
  let : Fact p.Prime := ⟨hprime⟩
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨a, b, hsum, hprod, hab, hnorm⟩ := OMA.A309581.pell_roots p hp
  have hneg : (-1 : K) ≠ 1 := by
    rw [ne_eq, neg_eq_iff_add_eq_zero, ← two_mul, mul_one, ← Nat.cast_two,
      CharP.cast_eq_zero_iff K p]
    exact fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hq : p + 1 = 4 * ((p + 1) / 4) := by omega
  obtain ⟨d, hd, hzero, hreturn⟩ :=
    OMA.A309581.zero_and_period_indices (by omega : 0 < (p + 1) / 4)
      hsum hprod hab hneg (hq ▸ hnorm)
  have hzero' (n : ℕ) : p ∣ pell n ↔ d ∣ n :=
    (CharP.cast_eq_zero_iff K p (pell n)).symm.trans (hzero n)
  have hnext (n : ℕ) : pell n % p = 1 % p ↔ (pell n : K) = 1 := by
    let f := algebraMap (ZMod p) K
    rw [← map_natCast f, ← map_one f, f.injective.eq_iff]
    simpa only [Nat.cast_one, Nat.ModEq] using (ZMod.natCast_eq_natCast_iff (pell n) 1 p).symm
  have hperiod : period p = 2 * d := by
    apply IsLeast.csInf_eq
    change IsLeast {n : ℕ | 0 < n ∧ p ∣ pell n ∧ pell (n + 1) % p = 1 % p} (2 * d)
    have hmem (n : ℕ) :
        n ∈ {n : ℕ | 0 < n ∧ p ∣ pell n ∧ pell (n + 1) % p = 1 % p} ↔
        0 < n ∧ 2 * d ∣ n := by
      simp only [Set.mem_ofPred_eq, ← CharP.cast_eq_zero_iff K p, hnext, hreturn]
    refine ⟨(hmem _).mpr ⟨by omega, dvd_rfl⟩, ?_⟩
    intro n hn
    obtain ⟨hnpos, hndvd⟩ := (hmem n).mp hn
    exact Nat.le_of_dvd hnpos hndvd
  have hindices : ((Finset.range (2 * d)).filter (fun n => p ∣ pell n)) = {0, d} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, hzero', Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, k, rfl⟩
      have hk : k < 2 := (Nat.mul_lt_mul_left hd).mp (by rwa [mul_comm 2 d] at hlt)
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨by omega, dvd_zero d⟩
      · exact ⟨by omega, dvd_rfl⟩
  rw [zeros, hperiod, hindices]
  simp [Nat.ne_of_lt hd, Finset.card_insert_of_notMem]
