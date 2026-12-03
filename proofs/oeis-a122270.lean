import OMAStatements.S_oeis_a122270
import Mathlib

open OMA.S_oeis_a122270

lemma a122270_dvd_power_difference
    (p r : ℕ) (hr : 0 < r) (x y : ℤ)
    (h : (p : ℤ) ^ r ∣ x - y) (k : ℕ) :
    (p : ℤ) ^ (r + k) ∣ x ^ (2 * p ^ k) - y ^ (2 * p ^ k) := by
  induction k with
  | zero =>
      simpa only [Nat.add_zero, pow_zero, mul_one] using
        h.trans (sub_dvd_pow_sub_pow x y 2)
  | succ k ih =>
      have hpdiv : (p : ℤ) ∣ (p : ℤ) ^ (r + k) := by
        have ht : r + k = (r + k - 1) + 1 := by omega
        rw [ht, pow_succ']
        exact dvd_mul_right _ _
      have hdiff : (p : ℤ) ∣ x ^ (2 * p ^ k) - y ^ (2 * p ^ k) :=
        hpdiv.trans ih
      have hstep := mul_dvd_mul (dvd_geom_sum₂_self (n := p) hdiff) ih
      rw [geom_sum₂_mul] at hstep
      have hexp : 2 * p ^ (k + 1) = (2 * p ^ k) * p := by
        rw [pow_succ, mul_assoc]
      rw [show r + (k + 1) = (r + k) + 1 by omega, pow_succ' (p : ℤ) (r + k),
        hexp, pow_mul x (2 * p ^ k) p, pow_mul y (2 * p ^ k) p]
      exact hstep

set_option maxHeartbeats 1500000 in
lemma a122270_dvd_power_sum {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (r : ℕ) (hr : 0 < r) (k : ℕ) :
    (p : ℤ) ^ (r + k) ∣ ∑ x ∈ Finset.range (p ^ r), (x : ℤ) ^ (2 * p ^ k) := by
  classical
  let m := p ^ r
  let n := 2 * p ^ k
  letI : NeZero m := ⟨pow_ne_zero r hp.ne_zero⟩
  have htwo : ¬ p ∣ (2 : ℕ) := by
    intro h
    have := Nat.le_of_dvd (by norm_num : 0 < (2 : ℕ)) h
    omega
  have hcop : Nat.Coprime 2 m := hp.coprime_pow_of_not_dvd (m := r) htwo
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime 2 hcop
  let f : ZMod m → ℤ := fun x => (x.val : ℤ) ^ n
  have hperm : (∑ x : ZMod m, f (u.mulLeft x)) = ∑ x : ZMod m, f x :=
    Equiv.sum_comp u.mulLeft f
  have hrange : (∑ x : ZMod m, f x) = ∑ x ∈ Finset.range m, (x : ℤ) ^ n := by
    refine Finset.sum_bij' (fun x _ => x.val) (fun x _ => (x : ZMod m))
      ?_ ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro x _
      exact Finset.mem_univ _
    · intro x _
      exact ZMod.natCast_zmod_val x
    · intro x hx
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)
    · intro x _
      rfl
  have hsum : (p : ℤ) ^ (r + k) ∣
      ∑ x : ZMod m, ((2 * (x.val : ℤ)) ^ n - f (u.mulLeft x)) := by
    apply Finset.dvd_sum
    intro x _
    have hdiff : (m : ℤ) ∣ 2 * (x.val : ℤ) - ((u.mulLeft x).val : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      simp [u]
    have hdiff' : (p : ℤ) ^ r ∣ 2 * (x.val : ℤ) - ((u.mulLeft x).val : ℤ) := by
      simpa only [m, Nat.cast_pow] using hdiff
    exact a122270_dvd_power_difference p r hr _ _ hdiff' k
  have hprod : (p : ℤ) ^ (r + k) ∣
      ((2 : ℤ) ^ n - 1) * (∑ x : ZMod m, f x) := by
    rw [Finset.sum_sub_distrib, hperm] at hsum
    simp only [mul_pow] at hsum
    change (p : ℤ) ^ (r + k) ∣
      (∑ x : ZMod m, (2 : ℤ) ^ n * f x) - (∑ x : ZMod m, f x) at hsum
    rw [← Finset.mul_sum] at hsum
    rw [sub_mul, one_mul]
    exact hsum
  have hfactor : ¬ (p : ℤ) ∣ (2 : ℤ) ^ n - 1 := by
    intro hdvd
    letI : Fact p.Prime := ⟨hp⟩
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ n - 1) p).mpr hdvd
    have hzero' : (2 : ZMod p) ^ n - 1 = 0 := by
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hzero
    have hsquare : (2 : ZMod p) ^ 2 - 1 = 0 := by
      simpa only [n, pow_mul, ZMod.pow_card_pow] using hzero'
    have hthree : (3 : ZMod p) = 0 := calc
      (3 : ZMod p) = (2 : ZMod p) ^ 2 - 1 := by ring
      _ = 0 := hsquare
    have hdiv : p ∣ (3 : ℕ) := (ZMod.natCast_eq_zero_iff 3 p).mp hthree
    have := Nat.le_of_dvd (by norm_num : 0 < (3 : ℕ)) hdiv
    omega
  change (p : ℤ) ^ (r + k) ∣ ∑ x ∈ Finset.range m, (x : ℤ) ^ n
  rw [← hrange]
  exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left (r + k) hfactor hprod

lemma a122270_faulhaber (m n : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ) ^ n) =
      (m : ℚ) ^ 2 *
        (∑ i ∈ Finset.range n,
          (bernoulli i * ((n + 1).choose i : ℚ) / ((n : ℚ) + 1)) *
            (m : ℚ) ^ (n - 1 - i)) +
      (m : ℚ) * bernoulli n := by
  rw [sum_range_pow, Finset.sum_range_succ, Finset.mul_sum]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have hsub : n + 1 - n = 1 := by omega
  have hlast :
      bernoulli n * ((n + 1).choose n : ℚ) * (m : ℚ) ^ (n + 1 - n) /
        ((n : ℚ) + 1) = (m : ℚ) * bernoulli n := by
    rw [Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one, hsub, pow_one]
    apply (div_eq_iff hn).2
    ring
  rw [hlast]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hexp : n + 1 - i = 2 + (n - 1 - i) := by omega
  rw [hexp, pow_add]
  ring

lemma a122270_clear_denominators (s : Finset ℕ) (f : ℕ → ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∃ c : ℕ → ℤ,
      ∀ i ∈ s, (D : ℚ) * f i = (c i : ℚ) := by
  let D := ∏ i ∈ s, (f i).den
  let c : ℕ → ℤ := fun i => (↑(D / (f i).den) : ℤ) * (f i).num
  refine ⟨D, ?_, c, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => (f i).den_ne_zero)
  · intro i hi
    have hdiv : (f i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (f j).den) hi
    have hcast : ((D / (f i).den : ℕ) : ℚ) * ((f i).den : ℚ) = (D : ℚ) := by
      simpa only [Nat.cast_mul] using
        congrArg (fun x : ℕ => (x : ℚ)) (Nat.div_mul_cancel hdiv)
    calc
      (D : ℚ) * f i =
          ((D / (f i).den : ℕ) : ℚ) * (((f i).den : ℚ) * f i) := by
        rw [← mul_assoc, hcast]
      _ = (c i : ℚ) := by
        simp only [Rat.den_mul_eq_num, c, Int.cast_mul, Int.cast_natCast]

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a122270.main := by
  intro p k hreg hp3 hk
  have hp : p.Prime := hreg.1
  let n := 2 * p ^ k
  let f : ℕ → ℚ := fun i =>
    bernoulli i * ((n + 1).choose i : ℚ) / ((n : ℚ) + 1)
  obtain ⟨D, hD0, c, hc⟩ := a122270_clear_denominators (Finset.range n) f
  obtain ⟨a, d, hd, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd hD0 p hp.ne_one
  let r := a + k
  let m := p ^ r
  have hr : 0 < r := by
    dsimp only [r]
    omega
  have hm : m ≠ 0 := pow_ne_zero r hp.ne_zero
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  let E : ℚ := ∑ i ∈ Finset.range n, f i * (m : ℚ) ^ (n - 1 - i)
  let w : ℤ := ∑ i ∈ Finset.range n, c i * (m : ℤ) ^ (n - 1 - i)
  have hE : (D : ℚ) * E = (w : ℚ) := by
    simp only [E, w, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, hc i hi]
  have hS : ((m : ℤ) * (p : ℤ) ^ k) ∣
      ∑ j ∈ Finset.range m, (j : ℤ) ^ n := by
    simpa only [m, n, Nat.cast_pow, pow_add] using a122270_dvd_power_sum hp hp3 r hr k
  obtain ⟨u, hu⟩ := hS
  have huQ : (∑ j ∈ Finset.range m, (j : ℚ) ^ n) =
      ((m : ℚ) * (p : ℚ) ^ k) * (u : ℚ) := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : ℚ)) hu
  have hF : (∑ j ∈ Finset.range m, (j : ℚ) ^ n) =
      (m : ℚ) ^ 2 * E + (m : ℚ) * bernoulli n := a122270_faulhaber m n
  have hB : bernoulli n + (m : ℚ) * E = (p : ℚ) ^ k * (u : ℚ) := by
    apply mul_left_cancel₀ hmQ
    calc
      (m : ℚ) * (bernoulli n + (m : ℚ) * E) =
          ∑ j ∈ Finset.range m, (j : ℚ) ^ n := by
        rw [hF]
        ring
      _ = (m : ℚ) * ((p : ℚ) ^ k * (u : ℚ)) := by rw [huQ, mul_assoc]
  have hDq : (D : ℚ) = (p : ℚ) ^ a * (d : ℚ) := by exact_mod_cast hD
  have hmcast : (m : ℚ) = (p : ℚ) ^ (a + k) := by
    change ((p ^ (a + k) : ℕ) : ℚ) = (p : ℚ) ^ (a + k)
    rw [Nat.cast_pow]
  have hdm : (d : ℚ) * (m : ℚ) = (p : ℚ) ^ k * (D : ℚ) := by
    rw [hmcast, hDq, pow_add]
    ring
  let z : ℤ := (d : ℤ) * u - w
  have hz : (d : ℚ) * bernoulli n = (p : ℚ) ^ k * (z : ℚ) := by
    calc
      (d : ℚ) * bernoulli n =
          (d : ℚ) * (bernoulli n + (m : ℚ) * E) -
            ((d : ℚ) * (m : ℚ)) * E := by ring
      _ = (p : ℚ) ^ k * (z : ℚ) := by
        rw [hB, hdm, mul_assoc ((p : ℚ) ^ k) (D : ℚ) E, hE]
        simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        ring
  have hcrossQ : (d : ℚ) * ((bernoulli n).num : ℚ) =
      (p : ℚ) ^ k * ((z : ℚ) * ((bernoulli n).den : ℚ)) := by
    calc
      (d : ℚ) * ((bernoulli n).num : ℚ) =
          ((d : ℚ) * bernoulli n) * ((bernoulli n).den : ℚ) := by
        rw [mul_assoc, Rat.mul_den_eq_num]
      _ = (p : ℚ) ^ k * ((z : ℚ) * ((bernoulli n).den : ℚ)) := by
        rw [hz, mul_assoc]
  have hcross : (d : ℤ) * (bernoulli n).num =
      (p : ℤ) ^ k * (z * ((bernoulli n).den : ℤ)) := by
    exact_mod_cast hcrossQ
  have hd' : ¬ (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hd
  change (p : ℤ) ^ k ∣ (bernoulli n).num
  exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left k hd' ⟨_, hcross⟩
