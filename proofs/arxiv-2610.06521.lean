import OMAStatements.S_arxiv_2610_06521

open OMA.S_arxiv_2610_06521

/- The homogeneous Bézout identities give divisibility by a constant times a power of y. -/
private theorem nonsplit_bezout (x y : ℤ) :
    (60 * x ^ 6 - 728 * x ^ 5 * y + 3584 * x ^ 4 * y ^ 2 - 10416 * x ^ 3 * y ^ 3 +
      23716 * x ^ 2 * y ^ 4 - 37240 * x * y ^ 5 + 12544 * y ^ 6) * Fns x y +
    (-3 * x ^ 2 + 28 * x * y - 63 * y ^ 2) * Hns x y = 87808 * y ^ 9 := by
  unfold Fns Hns
  ring

private theorem split_bezout (x y : ℤ) :
    (x ^ 9 - 15 * x ^ 8 * y + 92 * x ^ 7 * y ^ 2 - 295 * x ^ 6 * y ^ 3 + 505 * x ^ 5 * y ^ 4 -
      393 * x ^ 4 * y ^ 5 - 13 * x ^ 3 * y ^ 6 + 315 * x ^ 2 * y ^ 7 - 581 * x * y ^ 8 + 343 * y ^ 9) *
        (y * Fsp x y) +
    (y * (-x ^ 2 + 5 * x * y - 8 * y ^ 2)) * (x * Hsp x y) = 343 * y ^ 13 := by
  unfold Fsp Hsp
  ring

private theorem coprime_split_numerator (x y : ℤ) (h : IsCoprime y x) :
    IsCoprime y (x * Hsp x y) := by
  have hq (a b : ℤ) : IsCoprime y (x ^ 2 + y * (a * x + b * y)) :=
    (h.pow_right (n := 2)).add_mul_left_right _
  have h₁ : IsCoprime y (x + y) := by
    simpa using h.add_mul_left_right 1
  have h₂ : IsCoprime y (x ^ 2 - 5 * x * y + y ^ 2) := by
    rw [show x ^ 2 - 5 * x * y + y ^ 2 = x ^ 2 + y * (-5 * x + 1 * y) by ring]
    exact hq (-5) 1
  have h₃ : IsCoprime y (x ^ 2 - 5 * x * y + 8 * y ^ 2) := by
    rw [show x ^ 2 - 5 * x * y + 8 * y ^ 2 = x ^ 2 + y * (-5 * x + 8 * y) by ring]
    exact hq (-5) 8
  have h₄ : IsCoprime y (x ^ 4 - 5 * x ^ 3 * y + 8 * x ^ 2 * y ^ 2 - 7 * x * y ^ 3 + 7 * y ^ 4) := by
    rw [show x ^ 4 - 5 * x ^ 3 * y + 8 * x ^ 2 * y ^ 2 - 7 * x * y ^ 3 + 7 * y ^ 4 =
      x ^ 4 + y * (-5 * x ^ 3 + 8 * x ^ 2 * y - 7 * x * y ^ 2 + 7 * y ^ 3) by ring]
    exact (h.pow_right (n := 4)).add_mul_left_right _
  exact h.mul_right (((h₁.mul_right h₂).mul_right h₃).mul_right h₄)

private theorem gcd_bounds (x y : ℤ) (h : Int.gcd x y = 1) :
    Int.gcd (Fns x y) (Hns x y) ∣ 2 ^ 21 * 7 ^ 7 ∧
    Int.gcd (x * Hsp x y) (y * Fsp x y) ∣ 7 ^ 7 ∧
    Int.gcd y (Fns x y) = 1 ∧ Int.gcd y (Fsp x y) = 1 := by
  have hxy : IsCoprime y x := (Int.isCoprime_iff_gcd_eq_one.mpr h).symm
  have hns : IsCoprime y (Fns x y) := by
    rw [show Fns x y = x ^ 3 + y * (-7 * x ^ 2 + 7 * x * y + 7 * y ^ 2) by unfold Fns; ring]
    exact (hxy.pow_right (n := 3)).add_mul_left_right _
  have hsp : IsCoprime y (Fsp x y) := by
    rw [show Fsp x y = x ^ 3 + y * (-4 * x ^ 2 + 3 * x * y + y ^ 2) by unfold Fsp; ring]
    exact (hxy.pow_right (n := 3)).add_mul_left_right _
  refine ⟨?_, ?_, Int.isCoprime_iff_gcd_eq_one.mp hns, Int.isCoprime_iff_gcd_eq_one.mp hsp⟩
  · have hd₁ := Int.gcd_dvd_left (Fns x y) (Hns x y)
    have hd₂ := Int.gcd_dvd_right (Fns x y) (Hns x y)
    have hd : (Int.gcd (Fns x y) (Hns x y) : ℤ) ∣ 87808 * y ^ 9 := by
      rw [← nonsplit_bezout x y]
      exact dvd_add (dvd_mul_of_dvd_right hd₁ _) (dvd_mul_of_dvd_right hd₂ _)
    have hc := (hns.of_isCoprime_of_dvd_right hd₁).symm.pow_right (n := 9)
    have hn : Int.gcd (Fns x y) (Hns x y) ∣ 87808 := by
      exact_mod_cast hc.dvd_of_dvd_mul_right hd
    exact hn.trans (by norm_num)
  · have hd₁ := Int.gcd_dvd_left (x * Hsp x y) (y * Fsp x y)
    have hd₂ := Int.gcd_dvd_right (x * Hsp x y) (y * Fsp x y)
    have hd : (Int.gcd (x * Hsp x y) (y * Fsp x y) : ℤ) ∣ 343 * y ^ 13 := by
      rw [← split_bezout x y]
      exact dvd_add (dvd_mul_of_dvd_right hd₂ _) (dvd_mul_of_dvd_right hd₁ _)
    have hc := ((coprime_split_numerator x y hxy).of_isCoprime_of_dvd_right hd₁).symm.pow_right
      (n := 13)
    have hn : Int.gcd (x * Hsp x y) (y * Fsp x y) ∣ 343 := by
      exact_mod_cast hc.dvd_of_dvd_mul_right hd
    exact hn.trans (by norm_num)

private theorem not_both_dvd {x y : ℤ} (h : Int.gcd x y = 1) {p : ℕ} (hp : 1 < p)
    (hx : (p : ℤ) ∣ x) (hy : (p : ℤ) ∣ y) : False := by
  have hd := Int.dvd_gcd hx hy
  rw [h] at hd
  exact (Nat.le_of_dvd Nat.zero_lt_one hd).not_gt hp

private theorem seven_prime : Prime (7 : ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by decide)

private theorem seven_dvd_of_49_dvd {z k : ℤ}
    (h : (49 : ℤ) ∣ 7 * z ^ 3 + 49 * k) : (7 : ℤ) ∣ z := by
  have hz := (dvd_add_left (dvd_mul_right (49 : ℤ) k)).mp h
  obtain ⟨a, ha⟩ := hz
  exact seven_prime.dvd_of_dvd_pow (show (7 : ℤ) ∣ z ^ 3 from ⟨a, by omega⟩)

private theorem valuation_le {p n : ℕ} {a : ℤ} (hp : p ≠ 1)
    (h : ¬ (p : ℤ) ^ (n + 1) ∣ a) : padicValInt p a ≤ n := by
  have hn : ¬ n + 1 ≤ padicValInt p a :=
    fun hv => h ((padicValInt_dvd_iff_of_ne_one hp (n + 1) a).mpr (Or.inr hv))
  omega

/- Substituting the linear congruence modulo 7 into a root modulo 49 forces 7 ∣ y. -/
private theorem seven_adic (x y : ℤ) (h : Int.gcd x y = 1) :
    padicValInt 7 (Fns x y) ≤ 1 ∧ padicValInt 7 (Fsp x y) ≤ 1 ∧
    ((7 : ℤ) ∣ Fns x y ↔ (7 : ℤ) ∣ x) ∧ ((7 : ℤ) ∣ Fsp x y ↔ (7 : ℤ) ∣ x + y) := by
  have hns : (7 : ℤ) ∣ Fns x y ↔ (7 : ℤ) ∣ x := by
    rw [show Fns x y = x ^ 3 + 7 * (-x ^ 2 * y + x * y ^ 2 + y ^ 3) by unfold Fns; ring,
      dvd_add_left (dvd_mul_right _ _), seven_prime.dvd_pow_iff_dvd (by decide : 3 ≠ 0)]
  have hsp : (7 : ℤ) ∣ Fsp x y ↔ (7 : ℤ) ∣ x + y := by
    rw [show Fsp x y = (x + y) ^ 3 + 7 * (-x ^ 2 * y) by unfold Fsp; ring,
      dvd_add_left (dvd_mul_right _ _), seven_prime.dvd_pow_iff_dvd (by decide : 3 ≠ 0)]
  have hn49 : ¬ (49 : ℤ) ∣ Fns x y := by
    intro hd
    have hx := hns.mp (dvd_trans (by decide : (7 : ℤ) ∣ 49) hd)
    obtain ⟨a, ha⟩ := hx
    have hf : Fns x y = 7 * y ^ 3 + 49 * (7 * a ^ 3 - 7 * a ^ 2 * y + a * y ^ 2) := by
      rw [ha]
      unfold Fns
      ring
    exact not_both_dvd h (p := 7) (by decide) ⟨a, ha⟩ (seven_dvd_of_49_dvd (hf ▸ hd))
  have hs49 : ¬ (49 : ℤ) ∣ Fsp x y := by
    intro hd
    have hs := hsp.mp (dvd_trans (by decide : (7 : ℤ) ∣ 49) hd)
    obtain ⟨a, ha⟩ := hs
    have hf : Fsp x y = 7 * (-y) ^ 3 + 49 * (7 * a ^ 3 - 7 * a ^ 2 * y + 2 * a * y ^ 2) := by
      rw [show x = 7 * a - y by omega]
      unfold Fsp
      ring
    have hy : (7 : ℤ) ∣ y := by
      simpa using seven_dvd_of_49_dvd (z := -y) (hf ▸ hd)
    have hx : (7 : ℤ) ∣ x := by
      simpa using dvd_sub (show (7 : ℤ) ∣ x + y from ⟨a, ha⟩) hy
    exact not_both_dvd h (p := 7) (by decide) hx hy
  exact ⟨valuation_le (by decide) hn49, valuation_le (by decide) hs49, hns, hsp⟩

private theorem even_iff_not_odd {a : ℤ} : Even a ↔ ¬ Odd a :=
  Int.not_odd_iff_even.symm

private theorem split_odd_iff (x y : ℤ) : Odd (Fsp x y) ↔ Odd x ∨ Odd y := by
  have h3 : Odd (3 : ℤ) := by decide
  have h4 : ¬ Odd (4 : ℤ) := by decide
  simp only [Fsp, Int.odd_add, Int.odd_sub, Int.odd_pow, Int.odd_mul, even_iff_not_odd,
    h3, h4, show (3 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, or_false]
  tauto

private theorem nonsplit_odd_iff (x y : ℤ) : Odd (Fns x y) ↔ (Odd x ↔ ¬ Odd y) := by
  have h7 : Odd (7 : ℤ) := by decide
  simp only [Fns, Int.odd_add, Int.odd_sub, Int.odd_pow, Int.odd_mul, even_iff_not_odd,
    h7, show (3 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, or_false]
  tauto

-- adapted from `valuation` in proofs/oeis-a319053.lean
private theorem two_adic_of_odd (n : ℕ) (a : ℤ) (ha : Odd a) :
    padicValInt 2 ((2 : ℤ) ^ n * a) = n := by
  have hd : ¬ (2 : ℤ) ∣ a := by
    rwa [← even_iff_two_dvd, Int.not_even_iff_odd]
  have hn : a ≠ 0 := fun h0 => hd (h0.symm ▸ dvd_zero (2 : ℤ))
  induction n with
  | zero =>
    simpa only [pow_zero, one_mul] using padicValInt.eq_zero_of_not_dvd (p := 2) hd
  | succ n ih =>
    have hpow : (2 : ℤ) ^ n * a ≠ 0 := mul_ne_zero (by positivity) hn
    rw [pow_succ, mul_right_comm _ 2 a]
    exact (padicValInt_mul_eq_succ (p := 2) _ hpow).trans (congrArg (· + 1) ih)

private theorem parity (x y : ℤ) (h : Int.gcd x y = 1) :
    (padicValInt 2 (Fns x y) = 0 ∨ padicValInt 2 (Fns x y) = 3) ∧
    (padicValInt 2 (Fns x y) = 3 ↔ Odd x ∧ Odd y) ∧ Odd (Fsp x y) := by
  have hne : ¬ (Even x ∧ Even y) := fun ⟨hx, hy⟩ =>
    not_both_dvd h (p := 2) (by decide) (even_iff_two_dvd.mp hx) (even_iff_two_dvd.mp hy)
  have ho : Odd x ∨ Odd y := by
    rw [even_iff_not_odd, even_iff_not_odd] at hne
    tauto
  have hsp := (split_odd_iff x y).mpr ho
  by_cases hb : Odd x ∧ Odd y
  · have he : Even (x - y) :=
      Int.even_sub.mpr (iff_of_false (Int.not_even_iff_odd.mpr hb.1)
        (Int.not_even_iff_odd.mpr hb.2))
    obtain ⟨a, ha⟩ := he
    -- At two odd coordinates, dividing the non-split form by 8 gives an odd cubic value.
    let z : ℤ := a ^ 3 - 2 * a ^ 2 * y - a * y ^ 2 + y ^ 3
    have hf : Fns x y = 8 * z := by
      rw [show x = y + 2 * a by omega]
      unfold Fns z
      ring
    have hz : Odd z := by
      have hy := hb.2
      by_cases ha' : Odd a <;> simp [z, parity_simps, ha', hy]
    have hv : padicValInt 2 (Fns x y) = 3 := by
      rw [hf, ← show (2 : ℤ) ^ 3 = 8 by decide]
      exact two_adic_of_odd 3 z hz
    simp [hv, hb, hsp]
  · have hx : Odd (Fns x y) := by
      rw [nonsplit_odd_iff]
      tauto
    have hd : ¬ (2 : ℤ) ∣ Fns x y := by
      rwa [← even_iff_two_dvd, Int.not_even_iff_odd]
    have hv := padicValInt.eq_zero_of_not_dvd (p := 2) hd
    simp [hv, hb, hsp]

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_06521.main := by
  refine ⟨fun x y h => ⟨gcd_bounds x y h, seven_adic x y h, parity x y h⟩, ?_⟩
  intro x y
  unfold Fns Fsp
  ring
