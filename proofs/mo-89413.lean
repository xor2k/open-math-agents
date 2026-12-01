import OMAStatements.S_mo_89413

open Set Real

namespace OMA.Mo89413

private theorem convexOn_tsum {ι : Type*} {s : Set ℝ} {f : ι → ℝ → ℝ}
    (hs : Convex ℝ s) (hc : ∀ i, ConvexOn ℝ s (f i))
    (hf : ∀ x ∈ s, Summable (fun i ↦ f i x)) :
    ConvexOn ℝ s (fun x ↦ ∑' i, f i x) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hxy := hf (a * x + b * y) (hs hx hy ha hb hab)
  have hxa := (hf x hx).mul_left a
  have hyb := (hf y hy).mul_left b
  simpa only [smul_eq_mul, hxa.tsum_add hyb, tsum_mul_left] using
    hxy.tsum_le_tsum (fun i ↦ (hc i).2 hx hy ha hb hab) (hxa.add hyb)

private def term (q : ℝ) (n : ℕ) : ℝ := (-1 : ℝ) ^ n * q ^ (n ^ 2)

private theorem summable_term {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Summable (term q) := by
  refine (summable_geometric_of_lt_one hq hq').of_norm_bounded ?_
  intro n
  simp only [term, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_eq_abs, abs_of_nonneg hq]
  apply pow_le_pow_of_le_one hq hq'.le
  cases n with
  | zero => simp
  | succ n =>
    calc
      n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.succ_pos _)

private def pair (n : ℕ) (q : ℝ) : ℝ :=
  q ^ ((2 * n + 2) ^ 2) - q ^ ((2 * n + 3) ^ 2)

private theorem pair_eq (n : ℕ) (q : ℝ) :
    pair n q = term q (2 * n + 2) + term q (2 * n + 3) := by
  simp only [pair, term, pow_add, pow_mul (-1 : ℝ) 2 n, neg_one_sq, one_pow, one_mul]
  norm_num
  ring

-- Each positive even-indexed power dominates the curvature of the following odd power.
private theorem convex_pair (n : ℕ) : ConvexOn ℝ (Icc 0 (2 / 3)) (pair n) := by
  let k : ℕ := (2 * n + 2) ^ 2
  let m : ℕ := (2 * n + 3) ^ 2
  change ConvexOn ℝ (Icc 0 (2 / 3)) (fun q ↦ q ^ k - q ^ m)
  have hk : 2 ≤ k := by
    dsimp [k]
    exact le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega) _)
  have hm : 2 ≤ m := by
    dsimp [m]
    exact le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega) _)
  let d := 4 * n + 5
  have hmk : m = k + d := by dsimp [m, k, d]; ring
  have hexp : m - 1 - 1 = k - 1 - 1 + d := by omega
  have hcoef : (m : ℝ) * (m - 1 : ℕ) ≤ 6 * ((k : ℝ) * (k - 1 : ℕ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ k)]
    dsimp [m, k]
    push_cast
    have he : 6 * ((2 * (n : ℝ) + 2)^2 * ((2 * (n : ℝ) + 2)^2 - 1)) -
        (2 * (n : ℝ) + 3)^2 * ((2 * (n : ℝ) + 3)^2 - 1) =
        5 * (2 * (n : ℝ))^4 + 36 * (2 * (n : ℝ))^3 +
          85 * (2 * (n : ℝ))^2 + 66 * (2 * (n : ℝ)) := by ring
    exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤
        5 * (2 * (n : ℝ))^4 + 36 * (2 * (n : ℝ))^3 +
          85 * (2 * (n : ℝ))^2 + 66 * (2 * (n : ℝ))))
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun q ↦
    (k : ℝ) * q ^ (k - 1) - (m : ℝ) * q ^ (m - 1))
    (f'' := fun q ↦ (k : ℝ) * (k - 1 : ℕ) * q ^ (k - 1 - 1) -
      (m : ℝ) * (m - 1 : ℕ) * q ^ (m - 1 - 1))
    (convex_Icc 0 (2 / 3)) (by fun_prop) ?_ ?_ ?_
  · intro q _
    exact ((hasDerivAt_pow k q).sub (hasDerivAt_pow m q)).hasDerivWithinAt
  · intro q _
    convert (((hasDerivAt_pow (k - 1) q).const_mul (k : ℝ)).sub
      ((hasDerivAt_pow (m - 1) q).const_mul (m : ℝ))).hasDerivWithinAt using 1
    <;> first | rfl | ring
  · intro q hq
    have hq' := interior_subset hq
    have hq0 : 0 ≤ q := hq'.1
    have hd : q ^ d ≤ (2 / 3 : ℝ)^5 := calc
      _ ≤ (2 / 3 : ℝ)^d := pow_le_pow_left₀ hq0 hq'.2 _
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [d]; omega)
    rw [sub_nonneg, hexp, pow_add, ← mul_assoc,
      mul_right_comm ((m : ℝ) * (m - 1 : ℕ))]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0 _)
    calc
      (m : ℝ) * (m - 1 : ℕ) * q ^ d
          ≤ (6 * ((k : ℝ) * (k - 1 : ℕ))) * ((2 / 3 : ℝ)^5) :=
            mul_le_mul hcoef hd (by positivity) (by positivity)
      _ = (6 * (2 / 3 : ℝ)^5) * ((k : ℝ) * (k - 1 : ℕ)) := by ring
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show 6 * (2 / 3 : ℝ)^5 ≤ 1 by norm_num) (by positivity : 0 ≤ (k : ℝ) * (k - 1 : ℕ))

private theorem summable_pairs {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Summable (fun n ↦ pair n q) := by
  simp only [pair_eq]
  exact ((summable_term hq hq').comp_injective (i := fun n ↦ 2 * n + 2)
    (by intro a b h; dsimp at h; omega)).add ((summable_term hq hq').comp_injective
      (i := fun n : ℕ ↦ 2 * n + 3) (by intro a b h; dsimp at h; omega))

private theorem theta_eq_pairs {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    OMA.S_mo_89413.jacobiTheta0 q = 1 - 2 * q + 2 * ∑' n, pair n q := by
  have h := (summable_nat_add_iff 1).2 (summable_term hq hq')
  have he : Summable (fun n : ℕ ↦ term q (2 * n + 2)) := (summable_term hq hq').comp_injective
    (i := fun n : ℕ ↦ 2 * n + 2) (by intro a b h; dsimp at h; omega)
  have ho : Summable (fun n : ℕ ↦ term q (2 * n + 3)) := (summable_term hq hq').comp_injective
    (i := fun n : ℕ ↦ 2 * n + 3) (by intro a b h; dsimp at h; omega)
  have htail : (∑' n, pair n q) = ∑' n : ℕ, term q (n + 2) := by
    simp_rw [pair_eq]
    rw [he.tsum_add ho]
    exact tsum_even_add_odd (f := fun n ↦ term q (n + 2)) he
      (by simpa only [Nat.add_assoc] using ho)
  have hs : (∑' n : ℕ, term q (n + 1)) =
      -q + ∑' n : ℕ, term q (n + 2) := by
    rw [h.tsum_eq_zero_add]
    simp [term, Nat.add_assoc]
  unfold OMA.S_mo_89413.jacobiTheta0
  change 1 + 2 * (∑' n : ℕ, term q (n + 1)) = _
  rw [hs, htail]
  ring

private theorem convex_theta_low :
    ConvexOn ℝ (Icc 0 (2 / 3)) OMA.S_mo_89413.jacobiTheta0 := by
  have hsum := convexOn_tsum (convex_Icc 0 (2 / 3)) convex_pair
    (fun q hq ↦ summable_pairs hq.1 (hq.2.trans_lt (by norm_num)))
  have ha : ConvexOn ℝ (Icc 0 (2 / 3)) (fun q : ℝ ↦ 1 - 2 * q) := by
    refine ⟨convex_Icc 0 (2 / 3), ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    have h : 1 - 2 * (a * x + b * y) = a * (1 - 2 * x) + b * (1 - 2 * y) := by
      linear_combination -hab
    exact h.le
  refine (ha.add (hsum.smul (c := (2 : ℝ)) (by norm_num))).congr ?_
  intro q hq
  exact (theta_eq_pairs hq.1 (hq.2.trans_lt (by norm_num))).symm

noncomputable section

private def nomeTime (q : ℝ) : ℝ := -log q

private def gaussian (A q : ℝ) : ℝ :=
  exp (-log (nomeTime q) / 2 - A / nomeTime q)

private def gaussianDeriv (A q : ℝ) : ℝ :=
  (gaussian A q * ((nomeTime q / 2 - A) / nomeTime q ^ 2)) / q

private theorem nomeTime_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    0 < nomeTime q := neg_pos.mpr (log_neg h0 h1)

private theorem hasDerivAt_nomeTime {q : ℝ} (h0 : 0 < q) :
    HasDerivAt nomeTime (-q⁻¹) q :=
  (hasDerivAt_log h0.ne').neg

private theorem hasDerivAt_gaussian (A : ℝ) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (gaussian A) (gaussianDeriv A q) q := by
  have ht := (nomeTime_pos h0 h1).ne'
  have hg := (((hasDerivAt_nomeTime h0).log ht).neg.div_const 2).sub
    ((hasDerivAt_const q A).fun_div (hasDerivAt_nomeTime h0) ht)
  convert hg.exp using 1 <;> try rfl
  change gaussianDeriv A q = gaussian A q *
    (-(-q⁻¹ / nomeTime q) / 2 - (0 * nomeTime q - A * -q⁻¹) / nomeTime q ^ 2)
  unfold gaussianDeriv
  field_simp [h0.ne', ht]
  ring

private def gaussianSecondDeriv (A q : ℝ) : ℝ :=
  gaussian A q *
    (A * (A - 3 * nomeTime q) + 3 / 4 * nomeTime q ^ 2 +
      (A - nomeTime q / 2) * nomeTime q ^ 2) / (q ^ 2 * nomeTime q ^ 4)

private theorem hasDerivAt_gaussianDeriv (A : ℝ) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (gaussianDeriv A)
      (gaussianSecondDeriv A q) q := by
  have ht := (nomeTime_pos h0 h1).ne'
  have hK := (((hasDerivAt_nomeTime h0).div_const 2).sub_const A).fun_div
    ((hasDerivAt_nomeTime h0).pow 2) (pow_ne_zero _ ht)
  convert (((hasDerivAt_gaussian A h0 h1).fun_mul hK).fun_div (hasDerivAt_id q) h0.ne') using 1 <;>
    try rfl
  unfold gaussianDeriv gaussianSecondDeriv
  simp only [id_eq, Pi.pow_apply]
  field_simp [h0.ne', ht]
  ring

private theorem convex_gaussian (A : ℝ) (hA : 3 / 2 ≤ A) :
    ConvexOn ℝ (Ioo (exp (-(1 / 2))) 1) (gaussian A) := by
  have hq0 (q : ℝ) (hq : q ∈ Ioo (exp (-(1 / 2))) 1) : 0 < q :=
    (exp_pos _).trans hq.1
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := gaussianDeriv A)
    (f'' := gaussianSecondDeriv A)
    (convex_Ioo _ _) (fun q hq ↦
      (hasDerivAt_gaussian A (hq0 q hq) hq.2).continuousAt.continuousWithinAt) ?_ ?_ ?_
  · intro q hq
    have h := interior_subset hq
    exact (hasDerivAt_gaussian A (hq0 q h) h.2).hasDerivWithinAt
  · intro q hq
    have h := interior_subset hq
    exact (hasDerivAt_gaussianDeriv A (hq0 q h) h.2).hasDerivWithinAt
  · intro q hq
    have h := interior_subset hq
    have ht := nomeTime_pos (hq0 q h) h.2
    have ht' : nomeTime q < 1 / 2 := by
      have hh := log_lt_log (exp_pos _) h.1
      rw [log_exp] at hh
      unfold nomeTime
      linarith
    have ha : 0 ≤ A := by linarith
    have ha' : 0 ≤ A - 3 * nomeTime q := by linarith
    have ha'' : 0 ≤ A - nomeTime q / 2 := by linarith
    unfold gaussianSecondDeriv gaussian
    positivity

private def gaussianParameter (n : ℤ) : ℝ := π ^ 2 * ((n : ℝ) + 1 / 2) ^ 2

private theorem gaussianParameter_lower (n : ℤ) : 3 / 2 ≤ gaussianParameter n := by
  have h : (1 / 4 : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
    rcases le_or_gt 0 n with hn | hn
    · have hnr : (0 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [sq_nonneg (n : ℝ)]
    · have hn' : n ≤ -1 := by omega
      have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
      nlinarith [sq_nonneg ((n : ℝ) + 1)]
  have hp : (9 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three, sq_nonneg (π - 3)]
  unfold gaussianParameter
  calc
    (3 / 2 : ℝ) ≤ 9 * (1 / 4) := by norm_num
    _ ≤ _ := mul_le_mul hp h (by norm_num) (by positivity)

private def gaussianKernel (t : ℝ) (n : ℤ) : ℝ := exp (-gaussianParameter n / t)

private theorem summable_gaussianKernel {t : ℝ} (ht : 0 < t) :
    Summable (gaussianKernel t) := by
  have hc : 0 < π ^ 2 / t := by positivity
  have hg : Summable (fun n : ℕ ↦ gaussianKernel t (n : ℤ)) := by
    refine (summable_geometric_of_lt_one (exp_pos (-π ^ 2 / t)).le
      (exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_neg_of_pos hc))).of_norm_bounded ?_
    intro n
    unfold gaussianKernel
    rw [← Real.exp_nat_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    unfold gaussianParameter
    push_cast
    have h : (n : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    calc
      -(π ^ 2 * ((n : ℝ) + 1 / 2) ^ 2) / t
          = -(π ^ 2 / t) * ((n : ℝ) + 1 / 2) ^ 2 := by ring
      _ ≤ -(π ^ 2 / t) * (n : ℝ) := mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hc.le)
      _ = _ := by ring
  refine hg.of_nat_of_neg_add_one (hg.congr ?_)
  intro n
  unfold gaussianKernel gaussianParameter
  push_cast
  congr 1
  ring

private theorem gaussian_eq_mul (n : ℤ) (q : ℝ) :
    gaussian (gaussianParameter n) q =
      exp (-log (nomeTime q) / 2) * gaussianKernel (nomeTime q) n := by
  simp only [gaussian, gaussianKernel, ← exp_add]
  congr 1
  ring

private def intTerm (q : ℝ) (n : ℤ) : ℝ :=
  (-1 : ℝ) ^ n * exp ((n : ℝ) ^ 2 * log q)

private theorem intTerm_even (q : ℝ) : Function.Even (intTerm q) := by
  intro n
  simp only [intTerm, Int.cast_neg, neg_sq, neg_one_zpow_eq_ite, even_neg]

private theorem intTerm_nat {q : ℝ} (hq : 0 < q) (n : ℕ) :
    intTerm q (n : ℤ) = term q n := by
  simp only [intTerm, term, zpow_natCast, Int.cast_natCast]
  rw [← Nat.cast_pow, exp_nat_mul, exp_log hq]

private theorem intTerm_tsum {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    (∑' n : ℤ, intTerm q n) = OMA.S_mo_89413.jacobiTheta0 q := by
  have hn : Summable (fun n : ℕ ↦ intTerm q (n : ℤ)) := by
    simpa only [intTerm_nat h0] using summable_term h0.le h1
  have hs : Summable (fun n : ℕ ↦ intTerm q ((n + 1 : ℕ) : ℤ)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ intTerm q (n : ℤ)) 1).2 hn
  have hm : Summable (fun n : ℕ ↦ intTerm q (-((n : ℤ) + 1))) := hs.congr (by
    intro n
    rw [Int.natCast_succ]
    exact (intTerm_even q _).symm)
  calc
    (∑' n : ℤ, intTerm q n) =
        (∑' n : ℕ, intTerm q (n : ℤ)) + ∑' n : ℕ, intTerm q (-((n : ℤ) + 1)) :=
      tsum_of_nat_of_neg_add_one hn hm
    _ = intTerm q 0 + (∑' n : ℕ, intTerm q ((n + 1 : ℕ) : ℤ)) +
        ∑' n : ℕ, intTerm q ((n + 1 : ℕ) : ℤ) := by
      rw [hn.tsum_eq_zero_add]
      congr 1
      exact tsum_congr fun n ↦ by
        rw [Int.natCast_succ]
        exact intTerm_even q _
    _ = _ := by
      simp only [← Int.natCast_zero, intTerm_nat h0, OMA.S_mo_89413.jacobiTheta0, term,
        pow_zero, one_mul]
      ring

-- Poisson summation exchanges the alternating series for a sum over half-integers.
private theorem theta_eq_gaussian {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    OMA.S_mo_89413.jacobiTheta0 q =
      exp (log π / 2) * ∑' n : ℤ, gaussian (gaussianParameter n) q := by
  let t := nomeTime q
  have ht : 0 < t := nomeTime_pos h0 h1
  have ha : 0 < t / π := div_pos ht pi_pos
  have hL (n : ℤ) : Complex.exp
      (-(π : ℂ) * (↑(t / π) : ℂ) * (n : ℂ) ^ 2 +
        2 * (π : ℂ) * (-Complex.I / 2) * (n : ℂ)) = (intTerm q n : ℂ) := by
    have hc : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    have hquad : -(π : ℂ) * (↑(t / π) : ℂ) * (n : ℂ) ^ 2 =
        ↑((n : ℝ) ^ 2 * log q) := by
      push_cast
      dsimp [t, nomeTime]
      push_cast
      field_simp [hc]
    have hlin : 2 * (π : ℂ) * (-Complex.I / 2) * (n : ℂ) =
        (n : ℂ) * (-((π : ℂ) * Complex.I)) := by ring
    rw [hquad, hlin, Complex.exp_add, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp [intTerm, mul_comm]
  have hR (n : ℤ) : Complex.exp
      (-(π : ℂ) / (↑(t / π) : ℂ) * ((n : ℂ) + Complex.I * (-Complex.I / 2)) ^ 2) =
        (gaussianKernel t n : ℂ) := by
    rw [gaussianKernel, Complex.ofReal_exp]
    congr 1
    have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      calc
        _ = -(Complex.I ^ 2) / 2 := by ring
        _ = _ := by rw [Complex.I_sq]; norm_num
    rw [hI]
    unfold gaussianParameter
    push_cast
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp [hp, ht']
  have hP := Complex.tsum_exp_neg_quadratic (a := (↑(t / π) : ℂ))
    (by simpa only [Complex.ofReal_re] using ha) (-Complex.I / 2)
  simp_rw [hL, hR, ← Complex.ofReal_tsum] at hP
  rw [← intTerm_tsum h0 h1]
  have hc : (↑((t / π) ^ (1 / 2 : ℝ)) : ℂ) = (↑(t / π) : ℂ) ^ (1 / 2 : ℂ) := by
    simpa using Complex.ofReal_cpow ha.le (1 / 2 : ℝ)
  rw [← hc, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    Complex.ofReal_inj] at hP
  rw [hP]
  have hpref : 1 / (t / π) ^ (1 / 2 : ℝ) =
      exp (log π / 2) * exp (-log t / 2) := by
    rw [Real.rpow_def_of_pos ha, Real.log_div ht.ne' pi_pos.ne', one_div, ← Real.exp_neg, ← exp_add]
    congr 1
    ring
  rw [hpref]
  simp only [gaussian_eq_mul, tsum_mul_left, mul_assoc, t]

private theorem convex_theta_high :
    ConvexOn ℝ (Ioo (exp (-(1 / 2))) 1) OMA.S_mo_89413.jacobiTheta0 := by
  have hsum := convexOn_tsum (convex_Ioo (exp (-(1 / 2))) 1)
    (fun n : ℤ ↦ convex_gaussian (gaussianParameter n) (gaussianParameter_lower n)) (by
      intro q hq
      have ht := nomeTime_pos ((exp_pos _).trans hq.1) hq.2
      simpa only [gaussian_eq_mul] using
        (summable_gaussianKernel ht).mul_left (exp (-log (nomeTime q) / 2)))
  refine (hsum.smul (c := exp (log π / 2)) (exp_pos _).le).congr ?_
  intro q hq
  exact (theta_eq_gaussian ((exp_pos _).trans hq.1) hq.2).symm
end

-- A chord through the outer endpoints bounds the function on both sides of the overlap.
private theorem convexOn_Ico_of_overlap {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (hl : ConvexOn ℝ (Icc 0 b) f) (hr : ConvexOn ℝ (Ioo a 1) f) :
    ConvexOn ℝ (Ico 0 1) f := by
  refine convexOn_of_slope_mono_adjacent (convex_Ico 0 1) ?_
  intro x y z hx hz hxy hyz
  by_cases hzb : z ≤ b
  · exact hl.slope_mono_adjacent ⟨hx.1, (hxy.trans hyz).le.trans hzb⟩
      ⟨hx.1.trans (hxy.trans hyz).le, hzb⟩ hxy hyz
  by_cases hxa : a < x
  · exact hr.slope_mono_adjacent ⟨hxa, hx.2⟩ ⟨hxa.trans (hxy.trans hyz), hz.2⟩ hxy hyz
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  have hxc : x < c := (le_of_not_gt hxa).trans_lt hac
  have hdz : d < z := hdb.trans (lt_of_not_ge hzb)
  have hcL : c ∈ Icc 0 b := ⟨ha.trans hac.le, hcb.le⟩
  have hdL : d ∈ Icc 0 b := ⟨hcL.1.trans hcd.le, hdb.le⟩
  have hxL : x ∈ Icc 0 b := ⟨hx.1, hxc.le.trans hcL.2⟩
  have hcR : c ∈ Ioo a 1 := ⟨hac, hcb.trans hb⟩
  have hzR : z ∈ Ioo a 1 := ⟨hac.trans (hcd.trans hdz), hz.2⟩
  let chord (w : ℝ) := (z - w) * f x + (w - x) * f z
  let g (w : ℝ) := (z - x) * f w - chord w
  have hg {s : Set ℝ} (hf : ConvexOn ℝ s f) : ConvexOn ℝ s g := by
    have hc : ConcaveOn ℝ s chord := by
      refine ⟨hf.1, ?_⟩
      intro u hu v hv r t _ _ hrt
      simp only [smul_eq_mul, chord]
      have he : r * ((z - u) * f x + (u - x) * f z) +
          t * ((z - v) * f x + (v - x) * f z) =
          (z - (r * u + t * v)) * f x + (r * u + t * v - x) * f z := by
        linear_combination (z * f x - x * f z) * hrt
      exact he.le
    exact (hf.smul (c := z - x) (sub_nonneg.mpr (hxy.trans hyz).le)).sub hc
  have hgx : g x = 0 := by simp [g, chord]
  have hgz : g z = 0 := by simp [g, chord]
  have hc₁ := (hg hl).secant_mono_aux1 hxL hdL hxc hcd
  have hc₂ := (hg hr).secant_mono_aux1 hcR hzR hcd hdz
  rw [hgx, mul_zero, zero_add] at hc₁
  rw [hgz, mul_zero, add_zero] at hc₂
  have hgc : g c ≤ 0 := by
    by_contra! hp
    have hgap := mul_pos (sub_pos.mpr hcd) hp
    have hinc : g c < g d := by
      by_contra! hle
      have hh := mul_nonneg (sub_nonneg.mpr hxc.le) (sub_nonneg.mpr hle)
      nlinarith only [hc₁, hgap, hh]
    have hh := mul_nonneg (sub_nonneg.mpr (hcd.trans hdz).le) (sub_nonneg.mpr hinc.le)
    nlinarith only [hc₂, hgap, hh]
  have hgy : g y ≤ 0 := by
    rcases lt_trichotomy y c with hyc | rfl | hcy
    · have h := (hg hl).secant_mono_aux1 hxL hcL hxy hyc
      rw [hgx, mul_zero, zero_add] at h
      by_contra! hp
      exact (mul_pos (sub_pos.mpr hxc) hp).not_ge
        (h.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy.le) hgc))
    · exact hgc
    · have h := (hg hr).secant_mono_aux1 hcR hzR hcy hyz
      rw [hgz, mul_zero, add_zero] at h
      by_contra! hp
      exact (mul_pos (sub_pos.mpr (hcy.trans hyz)) hp).not_ge
        (h.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyz.le) hgc))
  apply (div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)).2
  dsimp [g, chord] at hgy
  linear_combination hgy

private theorem theta_convex : ConvexOn ℝ (Ico 0 1) OMA.S_mo_89413.jacobiTheta0 := by
  have h : exp (-(1 / 2 : ℝ)) < 2 / 3 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    have he := add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    norm_num at he ⊢
    exact he
  exact convexOn_Ico_of_overlap (exp_pos _).le h (by norm_num) convex_theta_low convex_theta_high

end OMA.Mo89413

theorem OMA.solution : type_of% @OMA.S_mo_89413.main :=
  OMA.Mo89413.theta_convex
