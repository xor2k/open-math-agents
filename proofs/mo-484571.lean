import OMAStatements.S_mo_484571
import Mathlib

private lemma sum_zmod_pow_eq_zero {m : ℕ} [NeZero m] {a : ZMod m} {k : ℕ}
    (ha : IsUnit a) (hunit : IsUnit (a ^ k - 1)) :
    ∑ x : ZMod m, x ^ k = 0 := by
  have hbij : Function.Bijective (fun x : ZMod m => a * x) := by
    refine Finite.injective_iff_bijective.mp fun x y hxy => ?_
    obtain ⟨u, rfl⟩ := ha
    calc
      x = (↑u⁻¹ : ZMod m) * (↑u * x) := by simp [← mul_assoc]
      _ = (↑u⁻¹ : ZMod m) * (↑u * y) := by rw [hxy]
      _ = y := by simp [← mul_assoc]
  have hsum : ∑ x : ZMod m, (a * x) ^ k = ∑ x : ZMod m, x ^ k :=
    Fintype.sum_bijective (fun x : ZMod m => a * x) hbij (fun x => (a * x) ^ k) (fun x => x ^ k)
      (fun _ => rfl)
  have hmul : a ^ k * ∑ x : ZMod m, x ^ k = ∑ x : ZMod m, x ^ k := by
    calc
      a ^ k * ∑ x : ZMod m, x ^ k = ∑ x : ZMod m, a ^ k * x ^ k := Finset.mul_sum _ _ _
      _ = ∑ x : ZMod m, (a * x) ^ k := by simp_rw [← mul_pow]
      _ = ∑ x : ZMod m, x ^ k := hsum
  have hzero : (a ^ k - 1) * ∑ x : ZMod m, x ^ k = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  obtain ⟨v, hv⟩ := hunit
  rw [← hv] at hzero
  calc
    ∑ x : ZMod m, x ^ k = (↑v⁻¹ : ZMod m) * (↑v * ∑ x : ZMod m, x ^ k) := by
      simp [← mul_assoc]
    _ = (↑v⁻¹ : ZMod m) * 0 := by rw [hzero]
    _ = 0 := mul_zero _

private lemma dvd_four_of_prime_gt_three {p : ℕ} (hp : 3 < p) :
    4 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h2 : (2 : ZMod 4) ^ 2 = 0 := by decide
  have h3 : (3 : ZMod 4) ^ 2 = 1 := by decide
  have hp0 : p ≠ 0 := by omega
  have hsq : ∀ x : ZMod 4, x ^ (2 * p) = x ^ 2 := by
    intro x
    rw [← ZMod.natCast_zmod_val x]
    have hlt : x.val < 4 := ZMod.val_lt x
    interval_cases x.val <;> rw [pow_mul]
    · simp [zero_pow hp0]
    · simp
    · rw [Nat.cast_ofNat, h2, zero_pow hp0]
    · rw [Nat.cast_ofNat, h3, one_pow]
  simp_rw [hsq]
  decide

private lemma dvd_twentyfive_of_prime_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    25 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h2_unit : IsUnit (2 : ZMod 25) := isUnit_iff_exists_inv.mpr ⟨13, by decide⟩
  have hpow_ge : 1 ≤ 2 ^ (2 * p) := Nat.one_le_pow _ _ (by omega)
  have hnot_dvd5 : ¬ 5 ∣ (2 ^ (2 * p) - 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    rw [pow_mul, show (2 : ZMod 5) ^ 2 = -1 by decide, ← Nat.div_add_mod p 2, hp_odd, pow_add,
      pow_mul]
    norm_num
    decide
  have hcop : Nat.Coprime (2 ^ (2 * p) - 1) 25 := by
    have hp5 : Nat.Prime 5 := by decide
    have h5 : Nat.Coprime (2 ^ (2 * p) - 1) 5 := (hp5.coprime_iff_not_dvd.mpr hnot_dvd5).symm
    simpa [show (25 : ℕ) = 5 ^ 2 by norm_num] using h5.pow_right 2
  have hunit : IsUnit ((2 : ZMod 25) ^ (2 * p) - 1) := by
    have hcast : ((2 ^ (2 * p) - 1 : ℕ) : ZMod 25) = (2 : ZMod 25) ^ (2 * p) - 1 := by
      rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [← hcast, ZMod.isUnit_iff_coprime]
    exact hcop
  have hsum0 := sum_zmod_pow_eq_zero h2_unit hunit
  have hsum_range : ∑ x : ZMod 25, x ^ (2 * p) =
      ∑ n ∈ Finset.range 25, (n : ZMod 25) ^ (2 * p) := by
    rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => (n : ZMod 25) ^ (2 * p)) 25]
    refine Fintype.sum_equiv (Equiv.refl (ZMod 25)) _ _ fun x => ?_
    exact congrArg (· ^ (2 * p)) (ZMod.natCast_zmod_val x).symm
  have hrange : Finset.range 25 = insert 0 (Finset.Icc 1 24) := by decide
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 24 := by decide
  rw [hsum_range, hrange, Finset.sum_insert h0not, Nat.cast_zero,
    zero_pow (by omega), zero_add] at hsum0
  exact hsum0

private lemma dvd_fortynine_of_prime_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    49 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h3_unit : IsUnit (3 : ZMod 49) := isUnit_iff_exists_inv.mpr ⟨33, by decide⟩
  have hpow_ge : 1 ≤ 3 ^ (2 * p) := Nat.one_le_pow _ _ (by omega)
  have hnot_dvd7 : ¬ 7 ∣ (3 ^ (2 * p) - 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
    rw [pow_mul, show (3 : ZMod 7) ^ 2 = 2 by decide]
    have hp_mod3 : p % 3 ≠ 0 := by
      intro h0
      have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have := hp.eq_one_or_self_of_dvd 3 h3dvd
      omega
    have h23 : (2 : ZMod 7) ^ 3 = 1 := by decide
    rw [← Nat.div_add_mod p 3, pow_add, pow_mul, h23, one_pow, one_mul]
    have hlt : p % 3 < 3 := Nat.mod_lt p (by omega)
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h2
    · rw [h1]; decide
    · rw [h2]; decide
  have hcop : Nat.Coprime (3 ^ (2 * p) - 1) 49 := by
    have hp7 : Nat.Prime 7 := by decide
    have h7 : Nat.Coprime (3 ^ (2 * p) - 1) 7 := (hp7.coprime_iff_not_dvd.mpr hnot_dvd7).symm
    simpa [show (49 : ℕ) = 7 ^ 2 by norm_num] using h7.pow_right 2
  have hunit : IsUnit ((3 : ZMod 49) ^ (2 * p) - 1) := by
    have hcast : ((3 ^ (2 * p) - 1 : ℕ) : ZMod 49) = (3 : ZMod 49) ^ (2 * p) - 1 := by
      rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [← hcast, ZMod.isUnit_iff_coprime]
    exact hcop
  have hsum0 := sum_zmod_pow_eq_zero h3_unit hunit
  have hsum_range : ∑ x : ZMod 49, x ^ (2 * p) =
      ∑ n ∈ Finset.range 49, (n : ZMod 49) ^ (2 * p) := by
    rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => (n : ZMod 49) ^ (2 * p)) 49]
    refine Fintype.sum_equiv (Equiv.refl (ZMod 49)) _ _ fun x => ?_
    exact congrArg (· ^ (2 * p)) (ZMod.natCast_zmod_val x).symm
  have hrange : Finset.range 49 = insert 0 (Finset.Icc (1 : ℕ) 48) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0not : (0 : ℕ) ∉ Finset.Icc (1 : ℕ) 48 := by simp
  have hsplit : Finset.Icc (1 : ℕ) 48 = Finset.Icc (1 : ℕ) 24 ∪ Finset.Icc (25 : ℕ) 48 := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (1 : ℕ) 24) (Finset.Icc (25 : ℕ) 48) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsum_range, hrange, Finset.sum_insert h0not, Nat.cast_zero,
    zero_pow (by omega), zero_add, hsplit, Finset.sum_union hdisj] at hsum0
  have hpair : ∑ n ∈ Finset.Icc (25 : ℕ) 48, (n : ZMod 49) ^ (2 * p) =
      ∑ n ∈ Finset.Icc (1 : ℕ) 24, (n : ZMod 49) ^ (2 * p) := by
    refine Finset.sum_bij (fun n _ => 49 - n) (fun n hn => ?_) (fun a ha b hb hab => ?_)
      (fun b hb => ?_) (fun n hn => ?_)
    · simp only [Finset.mem_Icc] at hn ⊢; omega
    · simp only [Finset.mem_Icc] at ha hb; omega
    · simp only [Finset.mem_Icc] at hb; exact ⟨49 - b, by simp; omega, by omega⟩
    · simp only [Finset.mem_Icc] at hn
      have hcast : ((49 - n : ℕ) : ZMod 49) = -(n : ZMod 49) := by
        rw [Nat.cast_sub (by omega), show ((49 : ℕ) : ZMod 49) = 0 by decide, zero_sub]
      rw [hcast, Even.neg_pow ⟨p, by ring⟩]
  rw [hpair, ← two_mul] at hsum0
  have h2_unit : IsUnit (2 : ZMod 49) := isUnit_iff_exists_inv.mpr ⟨25, by decide⟩
  obtain ⟨u, hu⟩ := h2_unit
  rw [← hu] at hsum0
  calc
    ∑ n ∈ Finset.Icc (1 : ℕ) 24, (n : ZMod 49) ^ (2 * p) =
        (↑u⁻¹ : ZMod 49) * (↑u * ∑ n ∈ Finset.Icc (1 : ℕ) 24, (n : ZMod 49) ^ (2 * p)) := by
      simp [← mul_assoc]
    _ = (↑u⁻¹ : ZMod 49) * 0 := by rw [hsum0]
    _ = 0 := mul_zero _

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  refine ⟨by decide, fun p hp hp3 => ?_⟩
  have h4 := dvd_four_of_prime_gt_three hp3
  have h25 := dvd_twentyfive_of_prime_gt_three hp hp3
  have h49 := dvd_fortynine_of_prime_gt_three hp hp3
  have h25_49 : 25 * 49 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h25 h49
  have h70 : 4 * (25 * 49) ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4 h25_49
  simpa [show (70 : ℕ) ^ 2 = 4 * (25 * 49) by norm_num] using h70
