import OMAStatements.S_mo_165461

/-!
# Proof of the hypergeometric integral limit

For integers `3 ≤ n ≤ T ≤ N` with `N = n.choose 2`, changing variables via
`t = u / (u + z * (1 - u))` transforms `P n N T z` (for `z > 0`) into a Laurent
polynomial in `z` whose coefficients are Beta moments of the terminating
hypergeometric polynomial `F N T u` against `(1 - u)^(n - 2)` and the
homogeneous expansion of `(u + z * (1 - u))^(N + 3 - 2n) * (2u + z * (1 - u))^(n - 2)`.
By finite-difference orthogonality, all moments multiplying negative powers of `z`
vanish identically, so `P n N T z` agrees on `(0, ∞)` with a polynomial in `z`
whose value at `z = 0` is the desired limit.
-/

namespace OMA.Proof_mo_165461

open scoped BigOperators

private lemma two_mul_le_choose_two_add_three {n N : ℕ} (hN : N = n.choose 2) (hn : 3 ≤ n) :
    2 * n ≤ N + 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hN, Nat.choose_two_right]
  have h1 : 2 * (k + 3) - 3 ≤ (k + 3) * (k + 3 - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    have hk : (k + 3) * (k + 3 - 1) = (k + 3) * (k + 2) := rfl
    rw [hk]
    have hmul : (2 * (k + 3) - 3) * 2 ≤ (k + 3) * (k + 2) := by
      have hsub : 2 * (k + 3) - 3 = 2 * k + 3 := by omega
      rw [hsub]
      nlinarith
    exact hmul
  omega

private lemma eval_ascPochhammer_eq_prod (a : ℝ) (j : ℕ) :
    Polynomial.eval a (ascPochhammer ℝ j) = ∏ i ∈ Finset.range j, (a + (i : ℝ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, Finset.prod_range_succ]
    simp

private lemma eval_ascPochhammer_neg_nat_of_gt {T j : ℕ} (h : T < j) :
    Polynomial.eval (-(T : ℝ)) (ascPochhammer ℝ j) = 0 := by
  rw [eval_ascPochhammer_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr h) ?_
  ring

private lemma eval_ascPochhammer_neg_nat_mul_factorial {T j : ℕ} (h : j ≤ T) :
    Polynomial.eval (-(T : ℝ)) (ascPochhammer ℝ j) * ((T - j).factorial : ℝ) =
      (-1 : ℝ) ^ j * (T.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : j ≤ T := Nat.le_of_succ_le h
    have hT : T - j = (T - (j + 1)) + 1 := by omega
    rw [ascPochhammer_succ_right, Polynomial.eval_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    have hfac : ((T - j).factorial : ℝ) = ((T - j : ℕ) : ℝ) * ((T - (j + 1)).factorial : ℝ) := by
      conv_lhs => rw [hT, Nat.factorial_succ, Nat.cast_mul]
      rw [hT]
    have hcoef : (-(T : ℝ) + (j : ℝ)) = -((T - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hj]
      ring
    calc
      Polynomial.eval (-(T : ℝ)) (ascPochhammer ℝ j) * (-(T : ℝ) + (j : ℝ)) *
          ((T - (j + 1)).factorial : ℝ)
        = Polynomial.eval (-(T : ℝ)) (ascPochhammer ℝ j) *
            ((-(T : ℝ) + (j : ℝ)) * ((T - (j + 1)).factorial : ℝ)) := by ring
      _ = Polynomial.eval (-(T : ℝ)) (ascPochhammer ℝ j) * (-((T - j).factorial : ℝ)) := by
          rw [hcoef, hfac]; ring
      _ = -(Polynomial.eval (-(T : ℝ)) (ascPochhammer ℝ j) * ((T - j).factorial : ℝ)) := by ring
      _ = -((-1 : ℝ) ^ j * (T.factorial : ℝ)) := by rw [ih hj]
      _ = (-1 : ℝ) ^ (j + 1) * (T.factorial : ℝ) := by rw [pow_succ]; ring

private lemma inv_factorial_mul_eval_ascPochhammer_neg_nat {T j : ℕ} (h : j ≤ T) :
    (j.factorial : ℝ)⁻¹ * Polynomial.eval (-(T : ℝ)) (ascPochhammer ℝ j) =
      (-1 : ℝ) ^ j * (T.choose j : ℝ) := by
  have hjne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hTjne : ((T - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (T - j))
  have hchoose : (T.choose j : ℝ) * (j.factorial : ℝ) * ((T - j).factorial : ℝ) = (T.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hpoch := eval_ascPochhammer_neg_nat_mul_factorial h
  calc
    (j.factorial : ℝ)⁻¹ * Polynomial.eval (-(T : ℝ)) (ascPochhammer ℝ j)
      = (j.factorial : ℝ)⁻¹ *
          ((Polynomial.eval (-(T : ℝ)) (ascPochhammer ℝ j) * ((T - j).factorial : ℝ)) /
            ((T - j).factorial : ℝ)) := by field_simp [hTjne]
    _ = (j.factorial : ℝ)⁻¹ * (((-1 : ℝ) ^ j * (T.factorial : ℝ)) / ((T - j).factorial : ℝ)) := by
        rw [hpoch]
    _ = (-1 : ℝ) ^ j * (T.choose j : ℝ) := by
        rw [← hchoose]
        field_simp [hjne, hTjne]

private lemma eval_ascPochhammer_nat_succ_mul_factorial (c j : ℕ) :
    Polynomial.eval ((c : ℝ) + 1) (ascPochhammer ℝ j) * (c.factorial : ℝ) =
      ((c + j).factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    have hfac : ((c + (j + 1)).factorial : ℝ) = ((c + j + 1 : ℕ) : ℝ) * ((c + j).factorial : ℝ) := by
      have : c + (j + 1) = (c + j) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.cast_mul]
    calc
      Polynomial.eval ((c : ℝ) + 1) (ascPochhammer ℝ j) * ((c : ℝ) + 1 + (j : ℝ)) * (c.factorial : ℝ)
        = (Polynomial.eval ((c : ℝ) + 1) (ascPochhammer ℝ j) * (c.factorial : ℝ)) *
            ((c + j + 1 : ℕ) : ℝ) := by push_cast; ring
      _ = ((c + j).factorial : ℝ) * ((c + j + 1 : ℕ) : ℝ) := by rw [ih]
      _ = ((c + (j + 1)).factorial : ℝ) := by rw [hfac]; ring

private lemma F_eq_sum {N T : ℕ} (hTN : T ≤ N) (u : ℝ) :
    OMA.S_mo_165461.F N T u =
      ∑ j ∈ Finset.range (T + 1),
        ((-1 : ℝ) ^ j * (T.choose j : ℝ) * ((N + j).factorial : ℝ) / (N.factorial : ℝ) *
          (((N + 1 - T).factorial : ℝ) / ((N + 1 - T + j).factorial : ℝ))) * u ^ j := by
  rw [OMA.S_mo_165461.F, ordinaryHypergeometric_eq_tsum]
  dsimp only
  have hvanish : ∀ j ∉ Finset.range (T + 1),
      ((j.factorial : ℝ)⁻¹ * Polynomial.eval (-(T : ℝ)) (ascPochhammer ℝ j) *
        Polynomial.eval ((N : ℝ) + 1) (ascPochhammer ℝ j) *
        (Polynomial.eval ((N : ℝ) + 2 - (T : ℝ)) (ascPochhammer ℝ j))⁻¹) • u ^ j = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [eval_ascPochhammer_neg_nat_of_gt hj]
    simp
  rw [tsum_eq_sum hvanish]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjT : j ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hc : (N : ℝ) + 2 - (T : ℝ) = ((N + 1 - T : ℕ) : ℝ) + 1 := by
    have h1 : T ≤ N + 1 := by omega
    rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
    ring
  have h1 := inv_factorial_mul_eval_ascPochhammer_neg_nat hjT
  have h2 := eval_ascPochhammer_nat_succ_mul_factorial N j
  have h3 := eval_ascPochhammer_nat_succ_mul_factorial (N + 1 - T) j
  have hNne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hNTne : ((N + 1 - T).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + 1 - T))
  have hNTjne : ((N + 1 - T + j).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + 1 - T + j))
  have hpoch_c : Polynomial.eval ((N : ℝ) + 2 - (T : ℝ)) (ascPochhammer ℝ j) =
      ((N + 1 - T + j).factorial : ℝ) / ((N + 1 - T).factorial : ℝ) := by
    rw [hc]
    exact eq_div_of_mul_eq hNTne h3
  have hpoch_b : Polynomial.eval ((N : ℝ) + 1) (ascPochhammer ℝ j) =
      ((N + j).factorial : ℝ) / (N.factorial : ℝ) :=
    eq_div_of_mul_eq hNne h2
  rw [smul_eq_mul, h1, hpoch_b, hpoch_c]
  field_simp [hNne, hNTne, hNTjne]

private lemma continuous_F {N T : ℕ} (hTN : T ≤ N) : Continuous (OMA.S_mo_165461.F N T) := by
  have hfun : OMA.S_mo_165461.F N T = fun u =>
      ∑ j ∈ Finset.range (T + 1),
        ((-1 : ℝ) ^ j * (T.choose j : ℝ) * ((N + j).factorial : ℝ) / (N.factorial : ℝ) *
          (((N + 1 - T).factorial : ℝ) / ((N + 1 - T + j).factorial : ℝ))) * u ^ j := by
    ext u
    exact F_eq_sum hTN u
  rw [hfun]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow j)

private lemma beta_integral_nat (a b : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b =
      (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow]
    have hfac : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hne1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    rw [hfac]
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero]
    field_simp [hne1, hne2]
  | succ b ih =>
    let h : ℝ → ℝ := fun u => u ^ (a + 1) * (1 - u) ^ (b + 1)
    let g : ℝ → ℝ := fun u =>
      ((a : ℝ) + 1) * (u ^ a * (1 - u) ^ (b + 1)) - ((b : ℝ) + 1) * (u ^ (a + 1) * (1 - u) ^ b)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (g u) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => x ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * u ^ a) u :=
        hasDerivAt_pow (a + 1) u
      have h2_lin : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
        (hasDerivAt_id u).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (b + 1))
          (((b + 1 : ℕ) : ℝ) * (1 - u) ^ b * (-1)) u :=
        (hasDerivAt_pow (b + 1) (1 - u)).comp u h2_lin
      have hmul : HasDerivAt h
          ((((a + 1 : ℕ) : ℝ) * u ^ a) * (1 - u) ^ (b + 1) +
            u ^ (a + 1) * (((b + 1 : ℕ) : ℝ) * (1 - u) ^ b * (-1))) u :=
        h1.mul h2
      refine hmul.congr_deriv ?_
      dsimp only [g]
      push_cast
      ring
    have hg_cont : Continuous g :=
      (continuous_const.mul ((continuous_pow a).mul ((continuous_const.sub continuous_id).pow (b + 1)))).sub
        (continuous_const.mul ((continuous_pow (a + 1)).mul ((continuous_const.sub continuous_id).pow b)))
    have hint : ∫ u in (0 : ℝ)..1, g u = h 1 - h 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 1)
    have hh0 : h 0 = 0 := by simp [h]
    have hh1 : h 1 = 0 := by simp [h]
    rw [hh0, hh1, sub_zero] at hint
    have hi1 : IntervalIntegrable (fun u : ℝ => ((a : ℝ) + 1) * (u ^ a * (1 - u) ^ (b + 1)))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul ((continuous_pow a).mul ((continuous_const.sub continuous_id).pow (b + 1)))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun u : ℝ => ((b : ℝ) + 1) * (u ^ (a + 1) * (1 - u) ^ b))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul ((continuous_pow (a + 1)).mul ((continuous_const.sub continuous_id).pow b))).intervalIntegrable 0 1
    have hsplit : ∫ u in (0 : ℝ)..1, g u =
        ((a : ℝ) + 1) * (∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ (b + 1)) -
          ((b : ℝ) + 1) * (∫ u in (0 : ℝ)..1, u ^ (a + 1) * (1 - u) ^ b) := by
      dsimp only [g]
      rw [intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit, ih (a + 1)] at hint
    have ha_ne : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hfac_a : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hfac_b : ((b + 1).factorial : ℝ) = ((b : ℝ) + 1) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hden_eq : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    have hden_ne : ((a + (b + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hI : ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ (b + 1) =
        (((b : ℝ) + 1) * ((a + 1).factorial : ℝ) * (b.factorial : ℝ) /
          ((a + 1 + b + 1).factorial : ℝ)) / ((a : ℝ) + 1) := by
      have hEq : (∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ (b + 1)) * ((a : ℝ) + 1) =
          ((b : ℝ) + 1) * (((a + 1).factorial : ℝ) * (b.factorial : ℝ) /
            ((a + 1 + b + 1).factorial : ℝ)) := by
        linarith [hint]
      rw [eq_div_iff ha_ne, hEq]
      ring
    rw [hI, hden_eq, hfac_a, hfac_b]
    field_simp [ha_ne, hden_ne]

private lemma alt_choose_sum_succ (T : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (T + 2), (-1 : ℝ) ^ j * ((T + 1).choose j : ℝ) * f j =
      ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ j * (T.choose j : ℝ) * (f j - f (j + 1)) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsplit : ∑ j ∈ Finset.range (T + 1),
      (-1 : ℝ) ^ (j + 1) * ((T + 1).choose (j + 1) : ℝ) * f (j + 1) =
      ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ (j + 1) * (T.choose j : ℝ) * f (j + 1) +
        ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ (j + 1) * (T.choose (j + 1) : ℝ) * f (j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hsplit]
  have hshift :
      ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ (j + 1) * (T.choose (j + 1) : ℝ) * f (j + 1) + f 0 =
        ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ j * (T.choose j : ℝ) * f j := by
    have hL :
        ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ (j + 1) * (T.choose (j + 1) : ℝ) * f (j + 1) =
          ∑ j ∈ Finset.range T, (-1 : ℝ) ^ (j + 1) * (T.choose (j + 1) : ℝ) * f (j + 1) := by
      rw [Finset.sum_range_succ]
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self T)]
      simp
    rw [hL]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  calc
    (∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ (j + 1) * (T.choose j : ℝ) * f (j + 1) +
        ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ (j + 1) * (T.choose (j + 1) : ℝ) * f (j + 1)) + f 0
      = (∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ (j + 1) * (T.choose (j + 1) : ℝ) * f (j + 1) + f 0) +
          ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ (j + 1) * (T.choose j : ℝ) * f (j + 1) := by ring
    _ = ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ j * (T.choose j : ℝ) * f j +
          ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ (j + 1) * (T.choose j : ℝ) * f (j + 1) := by
        rw [hshift]
    _ = ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ j * (T.choose j : ℝ) * (f j - f (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]
        ring

private lemma alt_choose_sum_pow_eq_zero (T k : ℕ) (hk : k < T) :
    ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ j * (T.choose j : ℝ) * (j : ℝ) ^ k = 0 := by
  induction T generalizing k with
  | zero => omega
  | succ T ih =>
    rw [alt_choose_sum_succ]
    have hdiff : ∀ j : ℕ, (j : ℝ) ^ k - ((j + 1 : ℕ) : ℝ) ^ k =
        -∑ i ∈ Finset.range k, (k.choose i : ℝ) * (j : ℝ) ^ i := by
      intro j
      have hpow : ((j + 1 : ℕ) : ℝ) ^ k = ∑ i ∈ Finset.range (k + 1), (j : ℝ) ^ i * (1 : ℝ) ^ (k - i) * (k.choose i : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using add_pow (j : ℝ) (1 : ℝ) k
      rw [hpow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
      have : ∑ i ∈ Finset.range k, (j : ℝ) ^ i * (k.choose i : ℝ) =
          ∑ i ∈ Finset.range k, (k.choose i : ℝ) * (j : ℝ) ^ i := by
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this]
      ring
    simp_rw [hdiff, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    have hzero : ∑ i ∈ Finset.range k,
        ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ j * (T.choose j : ℝ) * ((k.choose i : ℝ) * (j : ℝ) ^ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i < T := by
        have := Finset.mem_range.mp hi
        omega
      have hpull : ∑ j ∈ Finset.range (T + 1),
          (-1 : ℝ) ^ j * (T.choose j : ℝ) * ((k.choose i : ℝ) * (j : ℝ) ^ i) =
          (k.choose i : ℝ) * ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ j * (T.choose j : ℝ) * (j : ℝ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull, ih i hik, mul_zero]
    rw [hzero, neg_zero]

private lemma alt_choose_sum_poly_eq_zero {T : ℕ} {Q : Polynomial ℝ} (hdeg : Q.natDegree < T) :
    ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ j * (T.choose j : ℝ) * Q.eval (j : ℝ) = 0 := by
  have heval : ∀ j : ℕ, Q.eval (j : ℝ) = ∑ k ∈ Finset.range T, Q.coeff k * (j : ℝ) ^ k :=
    fun j => Polynomial.eval_eq_sum_range' hdeg (j : ℝ)
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkT : k < T := Finset.mem_range.mp hk
  have hpull : ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ j * (T.choose j : ℝ) * (Q.coeff k * (j : ℝ) ^ k) =
      Q.coeff k * ∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ j * (T.choose j : ℝ) * (j : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hpull, alt_choose_sum_pow_eq_zero T k hkT, mul_zero]

private lemma factorial_add_div_factorial (k d : ℕ) :
    ((k + d).factorial : ℝ) / (k.factorial : ℝ) =
      ∏ r ∈ Finset.range d, ((k : ℝ) + (r : ℝ) + 1) := by
  induction d with
  | zero =>
    have hkne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp [hkne]
  | succ d ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hkne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfac : ((k + (d + 1)).factorial : ℝ) = ((k : ℝ) + (d : ℝ) + 1) * ((k + d).factorial : ℝ) := by
      have : k + (d + 1) = (k + d) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    rw [hfac]
    field_simp [hkne]

private lemma integral_moment_F_eq_zero {N T m : ℕ} (hTN : T ≤ N) (hm : m + 2 ≤ T) :
    ∫ u in (0 : ℝ)..1, u ^ (N - 1 - m) * (1 - u) ^ m * OMA.S_mo_165461.F N T u = 0 := by
  have hfun : (fun u : ℝ => u ^ (N - 1 - m) * (1 - u) ^ m * OMA.S_mo_165461.F N T u) =
      fun u : ℝ => ∑ j ∈ Finset.range (T + 1),
        ((-1 : ℝ) ^ j * (T.choose j : ℝ) * ((N + j).factorial : ℝ) / (N.factorial : ℝ) *
          (((N + 1 - T).factorial : ℝ) / ((N + 1 - T + j).factorial : ℝ))) *
          (u ^ (N - 1 - m + j) * (1 - u) ^ m) := by
    ext u
    rw [F_eq_sum hTN u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [hfun]
  have hint : ∀ j ∈ Finset.range (T + 1), IntervalIntegrable
      (fun u : ℝ =>
        ((-1 : ℝ) ^ j * (T.choose j : ℝ) * ((N + j).factorial : ℝ) / (N.factorial : ℝ) *
          (((N + 1 - T).factorial : ℝ) / ((N + 1 - T + j).factorial : ℝ))) *
          (u ^ (N - 1 - m + j) * (1 - u) ^ m))
      MeasureTheory.volume 0 1 := by
    intro j _
    exact (continuous_const.mul ((continuous_pow (N - 1 - m + j)).mul ((continuous_const.sub continuous_id).pow m))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hint]
  have hterm : ∀ j ∈ Finset.range (T + 1),
      (∫ u in (0 : ℝ)..1,
        ((-1 : ℝ) ^ j * (T.choose j : ℝ) * ((N + j).factorial : ℝ) / (N.factorial : ℝ) *
          (((N + 1 - T).factorial : ℝ) / ((N + 1 - T + j).factorial : ℝ))) *
          (u ^ (N - 1 - m + j) * (1 - u) ^ m)) =
      ((m.factorial : ℝ) * ((N + 1 - T).factorial : ℝ) / (N.factorial : ℝ)) *
        ((-1 : ℝ) ^ j * (T.choose j : ℝ) *
          (((N - 1 - m + j).factorial : ℝ) / ((N + 1 - T + j).factorial : ℝ))) := by
    intro j _
    rw [intervalIntegral.integral_const_mul, beta_integral_nat (N - 1 - m + j) m]
    have hidx : N - 1 - m + j + m + 1 = N + j := by omega
    rw [hidx]
    have hNjne : ((N + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hNne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hNTjne : ((N + 1 - T + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hNjne, hNne, hNTjne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  let d : ℕ := T - 2 - m
  have hd_lt : d < T := by omega
  let Q : Polynomial ℝ :=
    ∏ r ∈ Finset.range d, (Polynomial.X + Polynomial.C ((N + 2 - T + r : ℕ) : ℝ))
  have hQ_eval : ∀ j : ℕ, Q.eval (j : ℝ) =
      (((N - 1 - m + j).factorial : ℝ) / ((N + 1 - T + j).factorial : ℝ)) := by
    intro j
    have hidx : (N + 1 - T + j) + d = N - 1 - m + j := by omega
    rw [← hidx, factorial_add_div_factorial (N + 1 - T + j) d]
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hle : T ≤ N + 2 := by omega
    have hcast : ((N + 2 - T + r : ℕ) : ℝ) = (N : ℝ) + 2 - (T : ℝ) + (r : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hle]
      push_cast
      ring
    have hcast2 : ((N + 1 - T + j : ℕ) : ℝ) + (r : ℝ) + 1 =
        (j : ℝ) + ((N : ℝ) + 2 - (T : ℝ) + (r : ℝ)) := by
      have hle1 : T ≤ N + 1 := by omega
      rw [Nat.cast_add, Nat.cast_sub hle1]
      push_cast
      ring
    rw [hcast, hcast2]
  have hQ_deg : Q.natDegree < T := by
    have hle1 : Q.natDegree ≤ ∑ r ∈ Finset.range d, (Polynomial.X + Polynomial.C ((N + 2 - T + r : ℕ) : ℝ)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have hle2 : ∑ r ∈ Finset.range d, (Polynomial.X + Polynomial.C ((N + 2 - T + r : ℕ) : ℝ)).natDegree = d := by
      have hterm_deg : ∀ r ∈ Finset.range d,
          (Polynomial.X + Polynomial.C ((N + 2 - T + r : ℕ) : ℝ)).natDegree = 1 :=
        fun r _ => Polynomial.natDegree_X_add_C _
      rw [Finset.sum_congr rfl hterm_deg]
      simp
    omega
  have hsum_zero : ∑ j ∈ Finset.range (T + 1),
      (-1 : ℝ) ^ j * (T.choose j : ℝ) * (((N - 1 - m + j).factorial : ℝ) / ((N + 1 - T + j).factorial : ℝ)) = 0 := by
    simp_rw [← hQ_eval]
    exact alt_choose_sum_poly_eq_zero hQ_deg
  rw [hsum_zero, mul_zero]

private lemma homog_poly_expand (p q : ℕ) (a b : ℝ) :
    (a + b) ^ p * (2 * a + b) ^ q =
      ∑ k ∈ Finset.range (p + q + 1),
        (((1 + Polynomial.X : Polynomial ℝ) ^ p * (2 + Polynomial.X) ^ q).coeff k) *
          a ^ (p + q - k) * b ^ k := by
  let Q : Polynomial ℝ := (1 + Polynomial.X : Polynomial ℝ) ^ p * (2 + Polynomial.X) ^ q
  have hdeg1 : (1 + Polynomial.X : Polynomial ℝ).natDegree = 1 := by
    rw [add_comm, ← Polynomial.C_1]
    exact Polynomial.natDegree_X_add_C 1
  have hdeg2 : (2 + Polynomial.X : Polynomial ℝ).natDegree = 1 := by
    have h2 : (2 : Polynomial ℝ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
    rw [add_comm, h2]
    exact Polynomial.natDegree_X_add_C 2
  have hQdeg : Q.natDegree < p + q + 1 := by
    have h1 := Polynomial.natDegree_mul_le (p := (1 + Polynomial.X : Polynomial ℝ) ^ p) (q := (2 + Polynomial.X : Polynomial ℝ) ^ q)
    have h2 := Polynomial.natDegree_pow_le (p := (1 + Polynomial.X : Polynomial ℝ)) (n := p)
    have h3 := Polynomial.natDegree_pow_le (p := (2 + Polynomial.X : Polynomial ℝ)) (n := q)
    rw [hdeg1, mul_one] at h2
    rw [hdeg2, mul_one] at h3
    dsimp only [Q]
    omega
  have hnonzero : ∀ x : ℝ, x ≠ 0 →
      (x + b) ^ p * (2 * x + b) ^ q =
        ∑ k ∈ Finset.range (p + q + 1), Q.coeff k * x ^ (p + q - k) * b ^ k := by
    intro x hx
    have heval := Polynomial.eval_eq_sum_range' hQdeg (b / x)
    have hQeval : Q.eval (b / x) = (1 + b / x) ^ p * (2 + b / x) ^ q := by
      dsimp only [Q]
      simp
    have hmul := congrArg (fun t => x ^ (p + q) * t) heval
    rw [hQeval] at hmul
    have hL : x ^ (p + q) * ((1 + b / x) ^ p * (2 + b / x) ^ q) = (x + b) ^ p * (2 * x + b) ^ q := by
      rw [pow_add]
      have hx1 : x ^ p * (1 + b / x) ^ p = (x + b) ^ p := by
        rw [← mul_pow]
        congr 1
        field_simp [hx]
      have hx2 : x ^ q * (2 + b / x) ^ q = (2 * x + b) ^ q := by
        rw [← mul_pow]
        congr 1
        field_simp [hx]
      calc
        x ^ p * x ^ q * ((1 + b / x) ^ p * (2 + b / x) ^ q)
          = (x ^ p * (1 + b / x) ^ p) * (x ^ q * (2 + b / x) ^ q) := by ring
        _ = (x + b) ^ p * (2 * x + b) ^ q := by rw [hx1, hx2]
    have hR : x ^ (p + q) * ∑ k ∈ Finset.range (p + q + 1), Q.coeff k * (b / x) ^ k =
        ∑ k ∈ Finset.range (p + q + 1), Q.coeff k * x ^ (p + q - k) * b ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ p + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : x ^ (p + q) = x ^ (p + q - k) * x ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      rw [hpow, div_pow]
      field_simp [hx]
    rw [hL, hR] at hmul
    exact hmul
  by_cases ha : a = 0
  · subst ha
    let fL : ℝ → ℝ := fun x => (x + b) ^ p * (2 * x + b) ^ q
    let fR : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (p + q + 1), Q.coeff k * x ^ (p + q - k) * b ^ k
    have hcL : Continuous fL :=
      ((continuous_id.add continuous_const).pow p).mul (((continuous_const.mul continuous_id).add continuous_const).pow q)
    have hcR : Continuous fR :=
      continuous_finsetSum _ fun k _ => (continuous_const.mul (continuous_pow (p + q - k))).mul continuous_const
    let seq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hL_tend : Filter.Tendsto (fL ∘ seq) Filter.atTop (nhds (fL 0)) :=
      (hcL.tendsto 0).comp hseq_tend
    have hR_tend : Filter.Tendsto (fR ∘ seq) Filter.atTop (nhds (fR 0)) :=
      (hcR.tendsto 0).comp hseq_tend
    have heq_seq : fL ∘ seq = fR ∘ seq := by
      ext m
      exact hnonzero (seq m) (by positivity)
    rw [heq_seq] at hL_tend
    exact tendsto_nhds_unique hL_tend hR_tend
  · exact hnonzero a ha

private noncomputable def E (z u : ℝ) : ℝ := u + z * (1 - u)
private noncomputable def φ (z u : ℝ) : ℝ := u / E z u
private noncomputable def φ' (z u : ℝ) : ℝ := z / (E z u) ^ 2

private lemma E_pos {z u : ℝ} (hz : 0 < z) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 < E z u := by
  dsimp only [E]
  by_cases h : u = 0
  · subst h; simpa using hz
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h)
    have hzu : 0 ≤ z * (1 - u) := mul_nonneg hz.le (sub_nonneg.mpr hu1)
    linarith

private lemma φ_mem_Icc {z u : ℝ} (hz : 0 < z) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    φ z u ∈ Set.Icc (0 : ℝ) 1 := by
  have hE : 0 < E z u := E_pos hz hu.1 hu.2
  refine ⟨div_nonneg hu.1 hE.le, ?_⟩
  rw [φ, div_le_one hE]
  dsimp only [E]
  have hzu : 0 ≤ z * (1 - u) := mul_nonneg hz.le (sub_nonneg.mpr hu.2)
  linarith

private lemma one_sub_one_sub_z_mul_pos {z t : ℝ} (hz : 0 < z) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 - (1 - z) * t := by
  have hrew : 1 - (1 - z) * t = (1 - t) + z * t := by ring
  rw [hrew]
  by_cases h : t = 0
  · subst h; norm_num
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
    have hzt : 0 < z * t := mul_pos hz ht_pos
    linarith

private lemma P_eq_sum_of_pos {n N T : ℕ} (hN : N = n.choose 2) (hn : 3 ≤ n) (hnT : n ≤ T)
    (hTN : T ≤ N) {z : ℝ} (hz : 0 < z) :
    OMA.S_mo_165461.P n N T z =
      ∑ k ∈ Finset.range (N + 1 - n + 1),
        (((1 + Polynomial.X : Polynomial ℝ) ^ (N + 3 - 2 * n) *
          (2 + Polynomial.X) ^ (n - 2)).coeff k) *
          (z ^ k / z ^ (T + 1 - n)) *
          ∫ u in (0 : ℝ)..1, u ^ (N + 1 - n - k) * (1 - u) ^ (n - 2 + k) * OMA.S_mo_165461.F N T u := by
  have h2n : 2 * n ≤ N + 3 := two_mul_le_choose_two_add_three hN hn
  let g : ℝ → ℝ := fun t =>
    (1 - t ^ 2) ^ (n - 2) / (1 - (1 - z) * t) ^ (N + 1) *
      OMA.S_mo_165461.F N T (t * z / (1 - (1 - z) * t))
  have hφ_cont : ContinuousOn (φ z) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_id.div ?_ fun u hu => (E_pos hz hu.1 hu.2).ne'
    exact continuousOn_id.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have hφ_deriv : ∀ u ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivWithinAt (φ z) (φ' z u) (Set.Ioi u) u := by
    intro u hu
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
    have hE : E z u ≠ 0 := (E_pos hz hu.1.le hu.2.le).ne'
    have hE_deriv : HasDerivAt (E z) (1 - z) u := by
      have hd0 : HasDerivAt (E z) (1 + z * (-1)) u :=
        (hasDerivAt_id u).add (((hasDerivAt_id u).const_sub (1 : ℝ)).const_mul z)
      exact hd0.congr_deriv (by ring)
    have hd := (hasDerivAt_id u).div hE_deriv hE
    have hq : φ' z u = (1 * E z u - u * (1 - z)) / (E z u) ^ 2 := by
      dsimp only [φ', E]
      ring
    rw [hq]
    exact hd.hasDerivWithinAt
  have hφ'_cont : ContinuousOn (φ' z) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_const.div ?_ fun u hu => pow_ne_zero 2 (E_pos hz hu.1 hu.2).ne'
    exact (continuousOn_id.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).pow 2
  have hg_cont : ContinuousOn g (φ z '' Set.uIcc (0 : ℝ) 1) := by
    have himg : φ z '' Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      rintro _ ⟨u, hu, rfl⟩
      exact φ_mem_Icc hz hu
    refine ContinuousOn.mono ?_ himg
    have hnum : ContinuousOn (fun t : ℝ => (1 - t ^ 2) ^ (n - 2)) (Set.Icc 0 1) :=
      (continuousOn_const.sub (continuousOn_id.pow 2)).pow (n - 2)
    have hden : ContinuousOn (fun t : ℝ => (1 - (1 - z) * t) ^ (N + 1)) (Set.Icc 0 1) :=
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow (N + 1)
    have hden_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (1 - z) * t) ^ (N + 1) ≠ 0 := fun t ht =>
      pow_ne_zero (N + 1) (one_sub_one_sub_z_mul_pos hz ht.1 ht.2).ne'
    have harg : ContinuousOn (fun t : ℝ => t * z / (1 - (1 - z) * t)) (Set.Icc 0 1) :=
      (continuousOn_id.mul continuousOn_const).div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun t ht => (one_sub_one_sub_z_mul_pos hz ht.1 ht.2).ne'
    exact (hnum.div hden hden_ne).mul ((continuous_F hTN).comp_continuousOn harg)
  have hsub := (intervalIntegral.integral_comp_mul_deriv'' hφ_cont hφ_deriv hφ'_cont hg_cont).symm
  have hφ0 : φ z 0 = 0 := by simp [φ, E]
  have hφ1 : φ z 1 = 1 := by simp [φ, E]
  rw [hφ0, hφ1] at hsub
  have hP : OMA.S_mo_165461.P n N T z =
      ∫ u in (0 : ℝ)..1, z ^ (N + 1 - T) * (g (φ z u) * φ' z u) := by
    rw [OMA.S_mo_165461.P]
    change z ^ (N + 1 - T) * ∫ t in (0 : ℝ)..1, g t = _
    rw [hsub, ← intervalIntegral.integral_const_mul]
    rfl
  rw [hP]
  have hint_eq : IntervalIntegrable (fun u : ℝ => z ^ (N + 1 - T) * (g (φ z u) * φ' z u))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hgφ : ContinuousOn (fun u => g (φ z u)) (Set.uIcc 0 1) :=
      hg_cont.comp hφ_cont (Set.mapsTo_image _ _)
    exact continuousOn_const.mul (hgφ.mul hφ'_cont)
  have hintegrand : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      z ^ (N + 1 - T) * (g (φ z u) * φ' z u) =
        ∑ k ∈ Finset.range (N + 1 - n + 1),
          ((((1 + Polynomial.X : Polynomial ℝ) ^ (N + 3 - 2 * n) *
            (2 + Polynomial.X) ^ (n - 2)).coeff k) * (z ^ k / z ^ (T + 1 - n))) *
            (u ^ (N + 1 - n - k) * (1 - u) ^ (n - 2 + k) * OMA.S_mo_165461.F N T u) := by
    intro u hu
    have hEne : E z u ≠ 0 := (E_pos hz hu.1 hu.2).ne'
    have hzne : z ≠ 0 := hz.ne'
    have h1 : 1 - (1 - z) * φ z u = z / E z u := by
      dsimp only [φ]
      field_simp [hEne]
      dsimp only [E]
      ring
    have h2 : φ z u * z / (1 - (1 - z) * φ z u) = u := by
      rw [h1]
      dsimp only [φ]
      field_simp [hEne, hzne]
    have h3 : 1 - (φ z u) ^ 2 = z * (1 - u) * (2 * u + z * (1 - u)) / (E z u) ^ 2 := by
      dsimp only [φ]
      field_simp [hEne]
      dsimp only [E]
      ring
    have halg : z ^ (N + 1 - T) * (g (φ z u) * φ' z u) =
        (z ^ (T + 1 - n))⁻¹ * ((1 - u) ^ (n - 2) *
          (u + z * (1 - u)) ^ (N + 3 - 2 * n) * (2 * u + z * (1 - u)) ^ (n - 2) *
          OMA.S_mo_165461.F N T u) := by
      dsimp only [g, φ']
      rw [h2, h1, h3]
      have hzexp : N + 1 = (N + 1 - T) + (n - 2) + 1 + (T + 1 - n) := by omega
      have hEexp : N + 1 = (N + 3 - 2 * n) + 2 * (n - 2) + 2 := by omega
      rw [div_pow, div_pow, mul_pow, mul_pow, ← pow_mul]
      have hE_eq : (E z u) ^ (N + 1) =
          (E z u) ^ (N + 3 - 2 * n) * (E z u) ^ (2 * (n - 2)) * (E z u) ^ 2 := by
        conv_lhs => rw [hEexp, pow_add, pow_add]
      have hz_eq : z ^ (N + 1) = z ^ (N + 1 - T) * z ^ (n - 2) * z * z ^ (T + 1 - n) := by
        conv_lhs => rw [hzexp, pow_add, pow_add, pow_add, pow_one]
      rw [hE_eq, hz_eq]
      have hLHS :
          z ^ (N + 1 - T) *
              ((z ^ (n - 2) * (1 - u) ^ (n - 2) * (2 * u + z * (1 - u)) ^ (n - 2) /
                (E z u) ^ (2 * (n - 2)) /
                (z ^ (N + 1 - T) * z ^ (n - 2) * z * z ^ (T + 1 - n) /
                  ((E z u) ^ (N + 3 - 2 * n) * (E z u) ^ (2 * (n - 2)) * (E z u) ^ 2))) *
                OMA.S_mo_165461.F N T u * (z / (E z u) ^ 2)) =
            (z ^ (T + 1 - n))⁻¹ * ((1 - u) ^ (n - 2) *
              (E z u) ^ (N + 3 - 2 * n) * (2 * u + z * (1 - u)) ^ (n - 2) *
              OMA.S_mo_165461.F N T u) := by
        field_simp [hzne, hEne]
      rw [hLHS]
      dsimp only [E]
    rw [halg]
    have hhom := homog_poly_expand (N + 3 - 2 * n) (n - 2) u (z * (1 - u))
    have hexp : (N + 3 - 2 * n) + (n - 2) = N + 1 - n := by omega
    rw [hexp] at hhom
    have hmul_hom : (u + z * (1 - u)) ^ (N + 3 - 2 * n) * (2 * u + z * (1 - u)) ^ (n - 2) =
        ∑ k ∈ Finset.range (N + 1 - n + 1),
          ((1 + Polynomial.X : Polynomial ℝ) ^ (N + 3 - 2 * n) *
            (2 + Polynomial.X) ^ (n - 2)).coeff k *
            u ^ (N + 1 - n - k) * z ^ k * (1 - u) ^ k := by
      rw [hhom]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]
      ring
    have hpow_fac : (1 - u) ^ (n - 2) * (u + z * (1 - u)) ^ (N + 3 - 2 * n) * (2 * u + z * (1 - u)) ^ (n - 2) =
        (1 - u) ^ (n - 2) * ((u + z * (1 - u)) ^ (N + 3 - 2 * n) * (2 * u + z * (1 - u)) ^ (n - 2)) := by
      ring
    rw [hpow_fac, hmul_hom, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add (1 - u) (n - 2) k]
    ring
  have hcongr : ∫ u in (0 : ℝ)..1, z ^ (N + 1 - T) * (g (φ z u) * φ' z u) =
      ∫ u in (0 : ℝ)..1,
        ∑ k ∈ Finset.range (N + 1 - n + 1),
          ((((1 + Polynomial.X : Polynomial ℝ) ^ (N + 3 - 2 * n) *
            (2 + Polynomial.X) ^ (n - 2)).coeff k) * (z ^ k / z ^ (T + 1 - n))) *
            (u ^ (N + 1 - n - k) * (1 - u) ^ (n - 2 + k) * OMA.S_mo_165461.F N T u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact hintegrand u hu
  rw [hcongr]
  have hint_sum : ∀ k ∈ Finset.range (N + 1 - n + 1), IntervalIntegrable
      (fun u : ℝ =>
        ((((1 + Polynomial.X : Polynomial ℝ) ^ (N + 3 - 2 * n) *
          (2 + Polynomial.X) ^ (n - 2)).coeff k) * (z ^ k / z ^ (T + 1 - n))) *
          (u ^ (N + 1 - n - k) * (1 - u) ^ (n - 2 + k) * OMA.S_mo_165461.F N T u))
      MeasureTheory.volume 0 1 := by
    intro k _
    exact (continuous_const.mul
      (((continuous_pow (N + 1 - n - k)).mul ((continuous_const.sub continuous_id).pow (n - 2 + k))).mul
        (continuous_F hTN))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hint_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]

end OMA.Proof_mo_165461

theorem OMA.solution : type_of% @OMA.S_mo_165461.main := by
  intro n N T hN hn hnT hTN
  have h2n : 2 * n ≤ N + 3 := OMA.Proof_mo_165461.two_mul_le_choose_two_add_three hN hn
  let Q : Polynomial ℝ :=
    (1 + Polynomial.X : Polynomial ℝ) ^ (N + 3 - 2 * n) * (2 + Polynomial.X) ^ (n - 2)
  let R : ℝ → ℝ := fun z =>
    ∑ k ∈ Finset.range (N + 1 - n + 1),
      if k < T + 1 - n then 0
      else Q.coeff k * z ^ (k - (T + 1 - n)) *
        ∫ u in (0 : ℝ)..1, u ^ (N + 1 - n - k) * (1 - u) ^ (n - 2 + k) * OMA.S_mo_165461.F N T u
  have hR_cont : Continuous R := by
    refine continuous_finsetSum _ fun k _ => ?_
    split_ifs
    · exact continuous_const
    · exact (continuous_const.mul (continuous_pow (k - (T + 1 - n)))).mul continuous_const
  have hR_tend : Filter.Tendsto R (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (R 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hR_cont.tendsto 0)
  have hev : R =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] OMA.S_mo_165461.P n N T := by
    refine eventually_nhdsWithin_of_forall fun z hz => ?_
    rw [OMA.Proof_mo_165461.P_eq_sum_of_pos hN hn hnT hTN hz]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hlt
    · have hm : n - 2 + k + 2 ≤ T := by omega
      have hidx : N + 1 - n - k = N - 1 - (n - 2 + k) := by omega
      rw [hidx, OMA.Proof_mo_165461.integral_moment_F_eq_zero hTN hm, mul_zero]
    · have hkge : T + 1 - n ≤ k := not_lt.mp hlt
      have hpow : z ^ k / z ^ (T + 1 - n) = z ^ (k - (T + 1 - n)) := by
        have : z ^ k = z ^ (k - (T + 1 - n)) * z ^ (T + 1 - n) := by
          rw [← pow_add, Nat.sub_add_cancel hkge]
        rw [this]
        have hzne : z ≠ 0 := Set.mem_Ioi.mp hz |>.ne'
        field_simp [hzne]
      rw [hpow, mul_assoc]
  have hP_tend : Filter.Tendsto (OMA.S_mo_165461.P n N T) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (R 0)) :=
    hR_tend.congr' hev
  have hR0 : R 0 =
      Q.coeff (T + 1 - n) *
        ∫ u in (0 : ℝ)..1, u ^ (N - T) * (1 - u) ^ (T - 1) * OMA.S_mo_165461.F N T u := by
    dsimp only [R]
    have hmem : T + 1 - n ∈ Finset.range (N + 1 - n + 1) := by
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single (T + 1 - n)]
    · have hi1 : N + 1 - n - (T + 1 - n) = N - T := by omega
      have hi2 : n - 2 + (T + 1 - n) = T - 1 := by omega
      simp [hi1, hi2]
    · intro k _ hkne
      split_ifs with hlt
      · rfl
      · have hpos : k - (T + 1 - n) ≠ 0 := by omega
        simp [zero_pow hpos]
    · intro hnotmem
      exact absurd hmem hnotmem
  rw [hR0] at hP_tend
  exact hP_tend
