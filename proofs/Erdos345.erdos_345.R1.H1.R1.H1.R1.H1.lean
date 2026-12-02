import OMAReductions.R_Erdos345_erdos_345_R1_H1_R1_H1_R1
import Mathlib

/-! A dyadic interval of shifted primes supplies the divisors, and Euler's
totient formula bounds the loss in their weights. -/

namespace Erdos345Finite

open Finset

/-- Taking the factors in increasing order gives the telescoping bound on
the product of the ratios `p / (p - 1)`. -/
private lemma prod_le_card_mul_prod_pred (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have hp : 2 ≤ p := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, 2 ≤ q := fun q hq => hs q (mem_insert_of_mem hq)
    have hps : p ∉ s := fun h => (Nat.lt_irrefl p) (hmax _ h)
    have hcard : s.card ≤ p - 2 := by
      simpa only [Nat.card_Ico] using
        (card_le_card (show s ⊆ Ico 2 p from fun q hq => mem_Ico.mpr ⟨hs' q hq, hmax q hq⟩))
    have hpred : p - 1 + 1 = p := by omega
    have hlast : p * (s.card + 1) ≤ (s.card + 2) * (p - 1) := by
      calc
        _ = (p - 1 + 1) * (s.card + 1) := congrArg (· * (s.card + 1)) hpred.symm
        _ = (p - 1) * (s.card + 1) + (s.card + 1) := by rw [Nat.add_mul, one_mul]
        _ ≤ (p - 1) * (s.card + 1) + (p - 1) := Nat.add_le_add_left (by omega) _
        _ = _ := by ring
    rw [prod_insert hps, prod_insert hps, card_insert_of_notMem hps]
    calc
      _ ≤ p * ((s.card + 1) * ∏ q ∈ s, (q - 1)) := Nat.mul_le_mul_left _ (ih hs')
      _ = (p * (s.card + 1)) * ∏ q ∈ s, (q - 1) := by rw [mul_assoc]
      _ ≤ ((s.card + 2) * (p - 1)) * ∏ q ∈ s, (q - 1) := Nat.mul_le_mul_right _ hlast
      _ = _ := by rw [mul_assoc]

private lemma le_log_mul_totient (n : ℕ) (hn : 0 < n) :
    n ≤ (Nat.log 2 n + 1) * n.totient := by
  have hprime (p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p :=
    (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow : 2 ^ n.primeFactors.card ≤ n := by
    calc
      _ = ∏ _p ∈ n.primeFactors, (2 : ℕ) := (prod_const _).symm
      _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod' hprime
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hcard := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hpow
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) := prod_pos fun p hp =>
    Nat.sub_pos_of_lt (hprime p hp)
  apply Nat.le_of_mul_le_mul_right (c := ∏ p ∈ n.primeFactors, (p - 1)) _ hpos
  calc
    _ = n.totient * ∏ p ∈ n.primeFactors, p := (Nat.totient_mul_prod_primeFactors n).symm
    _ ≤ n.totient * ((n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, (p - 1)) :=
      Nat.mul_le_mul_left _ (prod_le_card_mul_prod_pred _ hprime)
    _ ≤ n.totient * ((Nat.log 2 n + 1) * ∏ p ∈ n.primeFactors, (p - 1)) := by
      gcongr
    _ = _ := by ac_rfl

end Erdos345Finite

open Finset in
theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1.H1
  intro k m hk L T P hP
  let τ := k.divisors.card
  have hτ : 0 < τ := card_pos.mpr ⟨k, Nat.mem_divisors_self _ hk.ne'⟩
  have shifted {p : ℕ} (hp : p ∈ P) : p.Prime ∧ 0 < p - 1 ∧ p - 1 ∣ k := by
    obtain ⟨hp', hdvd⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primesLE hp'
    exact ⟨hprime, Nat.sub_pos_of_lt hprime.one_lt, hdvd⟩
  let bin (p : ℕ) := Nat.log 2 (p - 1)
  have hmap (p : ℕ) (hp : p ∈ P) : bin p ∈ range L := by
    have hle := Nat.le_of_dvd hk (shifted hp).2.2
    exact mem_range.mpr (Nat.succ_le_succ (Nat.log_mono_right hle))
  have hsize : (range L).card * (4 * L * m) < P.card := by
    rw [card_range, show L * (4 * L * m) = 4 * L ^ 2 * m by ring]
    exact hP
  obtain ⟨i, _, hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hsize
  let S := P.filter (fun p => bin p = i)
  let D := S.image (fun p => p - 1)
  let x := 2 ^ (i + 1)
  let a := 2 * L * τ
  have hDcard : D.card = S.card := by
    apply card_image_of_injOn
    intro p hp q hq heq
    have hp' := (shifted (mem_filter.mp hp).1).1.two_le
    have hq' := (shifted (mem_filter.mp hq).1).1.two_le
    change p - 1 = q - 1 at heq
    omega
  have hD (d : ℕ) (hd : d ∈ D) : 0 < d ∧ d ∣ k ∧ 2 ^ i ≤ d ∧ d < x ∧ (d + 1).Prime := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨hpP, hpi⟩ := mem_filter.mp hp
    obtain ⟨hprime, hpos, hdvd⟩ := shifted hpP
    change Nat.log 2 (p - 1) = i at hpi
    have hlow := Nat.pow_log_le_self 2 hpos.ne'
    have hupp := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (p - 1)
    rw [hpi] at hlow hupp
    exact ⟨hpos, hdvd, hlow, hupp, by rwa [Nat.sub_add_cancel hprime.one_lt.le]⟩
  refine ⟨x, D, fun _ => a, ?_, ?_⟩
  · intro d hd
    obtain ⟨hpos, hdvd, hlow, _, _⟩ := hD d hd
    refine ⟨hpos, hdvd, ?_⟩
    calc
      a * x = T * 2 ^ i := by dsimp [a, x, T, τ]; rw [pow_succ]; ring
      _ ≤ T * d := Nat.mul_le_mul_left _ hlow
  have hweight (d : ℕ) (hd : d ∈ D) :
      τ ≤ (a * d.totient / d - d.divisors.card) *
        ((Nat.primesLE x).filter (fun p => d ∣ p - 1)).card := by
    obtain ⟨hpos, hdvd, _, hupp, hprime⟩ := hD d hd
    have htot : d ≤ L * d.totient :=
      (Erdos345Finite.le_log_mul_totient d hpos).trans
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_of_dvd hk hdvd))))
    have hquot : 2 * τ ≤ a * d.totient / d := by
      apply (Nat.le_div_iff_mul_le hpos).2
      calc
        _ ≤ (2 * τ) * (L * d.totient) := Nat.mul_le_mul_left _ htot
        _ = _ := by dsimp [a]; ring
    have hdivisors : d.divisors.card ≤ τ := by
      apply card_le_card
      intro e he
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp he).1.trans hdvd, hk.ne'⟩
    have hsub : τ ≤ a * d.totient / d - d.divisors.card := by omega
    have hone : 1 ≤ ((Nat.primesLE x).filter (fun p => d ∣ p - 1)).card := by
      apply card_pos.mpr
      exact ⟨d + 1, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hupp, hprime⟩, by simp⟩⟩
    simpa only [mul_one] using Nat.mul_le_mul hsub hone
  calc
    T * m = τ * (4 * L * m) := by dsimp [T, τ]; ring
    _ < τ * D.card := Nat.mul_lt_mul_of_pos_left (by simpa only [hDcard] using hi) hτ
    _ = ∑ _d ∈ D, τ := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum hweight
