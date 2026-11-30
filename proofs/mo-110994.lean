import OMAStatements.S_mo_110994

/-!
Proof of the residue-class Toeplitz paving estimates for periodic bounded functions.
We prove the four conjuncts: Fourier coefficient averaging via cell decomposition
and substitution, the cell-wise oscillation bound for `average f r - coeff f 0`,
the Toeplitz compression bound via Parseval's identity and Cauchy-Schwarz for
trigonometric polynomials, and the explicit `L / r` bound for `L`-Lipschitz symbols.
-/

noncomputable section

namespace OMA.P_mo_110994

open MeasureTheory Set
open scoped BigOperators Interval
open OMA.S_mo_110994

private def pt (r m : ℕ) : ℝ := (m : ℝ) / (r : ℝ)

private def fourierExp (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I)

private lemma continuous_fourierExp (k : ℤ) : Continuous (fourierExp k) := by
  unfold fourierExp
  fun_prop

private lemma pt_zero (r : ℕ) : pt r 0 = 0 := by simp [pt]

private lemma pt_self {r : ℕ} (hr : 0 < r) : pt r r = 1 := by
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp [pt, hrR]

private lemma pt_mono {r : ℕ} (_hr : 0 < r) {m n : ℕ} (hmn : m ≤ n) : pt r m ≤ pt r n := by
  unfold pt
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) (Nat.cast_nonneg r)

private lemma cell_subset {r : ℕ} (hr : 0 < r) (j : Fin r) :
    Icc (pt r j.val) (pt r (j.val + 1)) ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  refine ⟨?_, ?_⟩
  · exact le_trans (by rw [← pt_zero r]; exact pt_mono hr (Nat.zero_le _)) hx.1
  · exact le_trans hx.2 (by rw [← pt_self hr]; exact pt_mono hr j.isLt)

private lemma cell_uIcc_subset {r : ℕ} (hr : 0 < r) {m : ℕ} (hm : m < r) :
    uIcc (pt r m) (pt r (m + 1)) ⊆ uIcc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ pt r m := by
    rw [← pt_zero r]
    exact pt_mono hr (Nat.zero_le _)
  have hle : pt r m ≤ pt r (m + 1) := pt_mono hr (Nat.le_succ m)
  have h1 : pt r (m + 1) ≤ 1 := by
    rw [← pt_self hr]
    exact pt_mono hr hm
  rw [uIcc_of_le hle, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc h0 h1

private lemma intervalIntegrable_cell {f : ℝ → ℂ} (hf_int : IntervalIntegrable f volume 0 1)
    {r : ℕ} (hr : 0 < r) {m : ℕ} (hm : m < r) :
    IntervalIntegrable f volume (pt r m) (pt r (m + 1)) :=
  hf_int.mono_set (cell_uIcc_subset hr hm)

private lemma intervalIntegrable_shift {f : ℝ → ℂ} (hf_int : IntervalIntegrable f volume 0 1)
    {r : ℕ} (hr : 0 < r) (j : Fin r) :
    IntervalIntegrable (fun t => f ((t + (j.val : ℝ)) / (r : ℝ))) volume 0 1 := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrR_ne : (r : ℝ) ≠ 0 := hrR.ne'
  have hcell : IntervalIntegrable f volume (pt r j.val) (pt r (j.val + 1)) :=
    intervalIntegrable_cell hf_int hr j.isLt
  have hadd : IntervalIntegrable (fun t => f (t + (j.val : ℝ) / (r : ℝ))) volume 0 (1 / (r : ℝ)) := by
    have h := hcell.comp_add_right ((j.val : ℝ) / (r : ℝ))
    convert h using 1 <;> simp [pt, add_div]
  have hmul : IntervalIntegrable
      (fun t => f ((r : ℝ)⁻¹ * t + (j.val : ℝ) / (r : ℝ))) volume 0 1 := by
    have h := hadd.comp_mul_left (c := (r : ℝ)⁻¹)
    convert h using 1 <;> simp [hrR_ne]
  have heq : (fun t : ℝ => f ((t + (j.val : ℝ)) / (r : ℝ))) =
      (fun t => f ((r : ℝ)⁻¹ * t + (j.val : ℝ) / (r : ℝ))) := by
    ext t
    congr 1
    field_simp [hrR_ne]
  rw [heq]
  exact hmul

private lemma intervalIntegrable_average {f : ℝ → ℂ} (hf_int : IntervalIntegrable f volume 0 1)
    {r : ℕ} (hr : 0 < r) :
    IntervalIntegrable (S_mo_110994.average f r) volume 0 1 := by
  have hsum : IntervalIntegrable (fun t => ∑ j : Fin r, f ((t + (j.val : ℝ)) / (r : ℝ))) volume 0 1 := by
    have h := IntervalIntegrable.sum (Finset.univ : Finset (Fin r))
      (fun j _ => intervalIntegrable_shift hf_int hr j)
    have hfn : (fun t => ∑ j : Fin r, f ((t + (j.val : ℝ)) / (r : ℝ))) =
        ∑ j : Fin r, (fun t => f ((t + (j.val : ℝ)) / (r : ℝ))) := by
      ext t; simp
    rwa [hfn]
  have hmul := hsum.const_mul ((r : ℂ)⁻¹)
  have heq : S_mo_110994.average f r = (fun t => (r : ℂ)⁻¹ * ∑ j : Fin r, f ((t + (j.val : ℝ)) / (r : ℝ))) := by
    ext t
    simp only [S_mo_110994.average]
    rw [div_eq_inv_mul]
  rw [heq]
  exact hmul

private lemma integral_fourierExp (k : ℤ) :
    (∫ t in (0 : ℝ)..1, fourierExp k t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [fourierExp]
  · simp only [hk, ↓reduceIte]
    let c : ℂ := -2 * Real.pi * (k : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, hk, Complex.I_ne_zero]
    have hfun : (fun t : ℝ => fourierExp k t) = (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by
      ext t
      simp only [fourierExp, c]
      ring_nf
    rw [hfun, integral_exp_mul_complex hc]
    have hexp : Complex.exp (c * (1 : ℝ)) = 1 := by
      have harg : c * (1 : ℝ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp [c]
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    rw [hexp]
    simp

private lemma fourierExp_shift {r : ℕ} (hr : 0 < r) (k : ℤ) (j : ℕ) (t : ℝ) :
    fourierExp k t = fourierExp ((r : ℤ) * k) ((t + (j : ℝ)) / (r : ℝ)) := by
  have hrC_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold fourierExp
  have hexp : -2 * Real.pi * (((r : ℤ) * k : ℤ) : ℂ) * (((t + (j : ℝ)) / (r : ℝ) : ℝ) : ℂ) * Complex.I =
      -2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I +
        ((-(k * (j : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hrC_ne]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma coeff_average_eq {f : ℝ → ℂ} (hf_int : IntervalIntegrable f volume 0 1)
    {r : ℕ} (hr : 0 < r) (k : ℤ) :
    coeff (S_mo_110994.average f r) k = coeff f ((r : ℤ) * k) := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrR_ne : (r : ℝ) ≠ 0 := hrR.ne'
  have hrC_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold coeff S_mo_110994.average
  have hrew : (fun t : ℝ => (∑ j : Fin r, f ((t + (j.val : ℝ)) / (r : ℝ))) / (r : ℂ) *
      Complex.exp (-2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I)) =
      (fun t : ℝ => (r : ℂ)⁻¹ * ∑ j : Fin r,
        f ((t + (j.val : ℝ)) / (r : ℝ)) * fourierExp ((r : ℤ) * k) ((t + (j.val : ℝ)) / (r : ℝ))) := by
    ext t
    rw [div_eq_inv_mul, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← fourierExp_shift hr k j.val t]
    rfl
  rw [hrew, intervalIntegral.integral_const_mul]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      IntervalIntegrable (fun t : ℝ => f ((t + (j.val : ℝ)) / (r : ℝ)) *
        fourierExp ((r : ℤ) * k) ((t + (j.val : ℝ)) / (r : ℝ))) volume 0 1 := by
    intro j _
    have h1 := intervalIntegrable_shift hf_int hr j
    have h2 : Continuous (fun t : ℝ => fourierExp ((r : ℤ) * k) ((t + (j.val : ℝ)) / (r : ℝ))) :=
      (continuous_fourierExp _).comp (by fun_prop)
    exact h1.mul_continuousOn h2.continuousOn
  rw [intervalIntegral.integral_finsetSum hint]
  have hcell : ∀ j : Fin r,
      (∫ t in (0 : ℝ)..1, f ((t + (j.val : ℝ)) / (r : ℝ)) *
        fourierExp ((r : ℤ) * k) ((t + (j.val : ℝ)) / (r : ℝ))) =
      (r : ℂ) * ∫ u in pt r j.val..pt r (j.val + 1), f u * fourierExp ((r : ℤ) * k) u := by
    intro j
    have h1 : (fun t : ℝ => f ((t + (j.val : ℝ)) / (r : ℝ)) *
        fourierExp ((r : ℤ) * k) ((t + (j.val : ℝ)) / (r : ℝ))) =
        (fun t : ℝ => (fun u : ℝ => f u * fourierExp ((r : ℤ) * k) u)
          (t / (r : ℝ) + (j.val : ℝ) / (r : ℝ))) := by
      ext t
      rw [← add_div]
    rw [h1, intervalIntegral.integral_comp_div_add (fun u => f u * fourierExp ((r : ℤ) * k) u)
      hrR_ne ((j.val : ℝ) / (r : ℝ))]
    rw [Complex.real_smul]
    congr 2 <;> simp [pt, add_div, add_comm]
  simp_rw [hcell, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hrC_ne, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun m => ∫ u in pt r m..pt r (m + 1), f u * fourierExp ((r : ℤ) * k) u)]
  rw [intervalIntegral.sum_integral_adjacent_intervals]
  · rw [pt_zero r, pt_self hr]
    rfl
  · intro m hm
    exact (intervalIntegrable_cell hf_int hr hm).mul_continuousOn (continuous_fourierExp _).continuousOn

private lemma oscillation_bddAbove {f : ℝ → ℂ} {B : ℝ}
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    BddAbove {d : ℝ | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, d = ‖f x - f y‖} := by
  refine ⟨2 * B, ?_⟩
  rintro d ⟨x, hx, y, hy, rfl⟩
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha hy.1, le_trans hy.2 hb⟩
  calc
    ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add (hB x hx') (hB y hy')
    _ = 2 * B := by ring

private lemma oscillation_nonneg {f : ℝ → ℂ} {B : ℝ}
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    0 ≤ S_mo_110994.oscillation f a b := by
  unfold S_mo_110994.oscillation
  refine le_csSup (oscillation_bddAbove hB ha hb) ?_
  exact ⟨a, ⟨le_rfl, hab⟩, a, ⟨le_rfl, hab⟩, by simp⟩

private lemma norm_sub_le_oscillation {f : ℝ → ℂ} {B : ℝ}
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x - f y‖ ≤ S_mo_110994.oscillation f a b :=
  le_csSup (oscillation_bddAbove hB ha hb) ⟨x, hx, y, hy, rfl⟩

private lemma gap_nonneg {f : ℝ → ℂ} {B : ℝ}
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) {r : ℕ} (hr : 0 < r) :
    0 ≤ gap f r := by
  unfold gap
  refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (Nat.cast_nonneg r)
  have h0 : (0 : ℝ) ≤ pt r j.val := by rw [← pt_zero r]; exact pt_mono hr (Nat.zero_le _)
  have hle : pt r j.val ≤ pt r (j.val + 1) := pt_mono hr (Nat.le_succ _)
  have h1 : pt r (j.val + 1) ≤ 1 := by rw [← pt_self hr]; exact pt_mono hr j.isLt
  have hpt1 : (j.val : ℝ) / (r : ℝ) = pt r j.val := rfl
  have hpt2 : ((j.val : ℝ) + 1) / (r : ℝ) = pt r (j.val + 1) := by simp [pt]
  rw [hpt1, hpt2]
  exact oscillation_nonneg hB h0 hle h1

private lemma norm_average_sub_coeff_zero_le_gap {f : ℝ → ℂ}
    (hf_int : IntervalIntegrable f volume 0 1)
    {B : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B)
    {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖S_mo_110994.average f r x - coeff f 0‖ ≤ gap f r := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrR_ne : (r : ℝ) ≠ 0 := hrR.ne'
  have hrC_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hcoeff0 : coeff f 0 = ∑ j : Fin r, ∫ u in pt r j.val..pt r (j.val + 1), f u := by
    unfold coeff
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [← pt_zero r, ← pt_self hr,
      ← intervalIntegral.sum_integral_adjacent_intervals (a := pt r)
        (fun m hm => intervalIntegrable_cell hf_int hr hm)]
    exact (Fin.sum_univ_eq_sum_range (fun m => ∫ u in pt r m..pt r (m + 1), f u) r).symm
  have havg : S_mo_110994.average f r x =
      ∑ j : Fin r, ∫ _u in pt r j.val..pt r (j.val + 1), f ((x + (j.val : ℝ)) / (r : ℝ)) := by
    unfold S_mo_110994.average
    rw [div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const, Complex.real_smul]
    have hdiff : pt r (j.val + 1) - pt r j.val = (r : ℝ)⁻¹ := by
      simp [pt, add_div]
    rw [hdiff]
    push_cast
    rfl
  rw [havg, hcoeff0, ← Finset.sum_sub_distrib]
  have hsub : ∀ j : Fin r,
      (∫ _u in pt r j.val..pt r (j.val + 1), f ((x + (j.val : ℝ)) / (r : ℝ))) -
        (∫ u in pt r j.val..pt r (j.val + 1), f u) =
      ∫ u in pt r j.val..pt r (j.val + 1), (f ((x + (j.val : ℝ)) / (r : ℝ)) - f u) := fun j =>
    (intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_cell hf_int hr j.isLt)).symm
  simp_rw [hsub]
  calc
    ‖∑ j : Fin r, ∫ u in pt r j.val..pt r (j.val + 1), (f ((x + (j.val : ℝ)) / (r : ℝ)) - f u)‖
      ≤ ∑ j : Fin r, ‖∫ u in pt r j.val..pt r (j.val + 1),
          (f ((x + (j.val : ℝ)) / (r : ℝ)) - f u)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin r, S_mo_110994.oscillation f (pt r j.val) (pt r (j.val + 1)) * (r : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hle : pt r j.val ≤ pt r (j.val + 1) := pt_mono hr (Nat.le_succ _)
      have h0 : (0 : ℝ) ≤ pt r j.val := by rw [← pt_zero r]; exact pt_mono hr (Nat.zero_le _)
      have h1 : pt r (j.val + 1) ≤ 1 := by rw [← pt_self hr]; exact pt_mono hr j.isLt
      have hx_cell : (x + (j.val : ℝ)) / (r : ℝ) ∈ Icc (pt r j.val) (pt r (j.val + 1)) := by
        constructor
        · rw [pt, add_div]
          exact le_add_of_nonneg_of_le (div_nonneg hx.1 (Nat.cast_nonneg r)) le_rfl
        · rw [pt]; push_cast
          exact div_le_div_of_nonneg_right (by linarith [hx.2]) (Nat.cast_nonneg r)
      have hbound : ∀ u ∈ Ι (pt r j.val) (pt r (j.val + 1)),
          ‖f ((x + (j.val : ℝ)) / (r : ℝ)) - f u‖ ≤ S_mo_110994.oscillation f (pt r j.val) (pt r (j.val + 1)) := by
        intro u hu
        rw [uIoc_of_le hle] at hu
        exact norm_sub_le_oscillation hB h0 h1 hx_cell ⟨hu.1.le, hu.2⟩
      have hlen : |pt r (j.val + 1) - pt r j.val| = (r : ℝ)⁻¹ := by
        have hdiff : pt r (j.val + 1) - pt r j.val = (r : ℝ)⁻¹ := by simp [pt, add_div]
        rw [hdiff, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg r))]
      simpa [hlen] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = gap f r := by
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      simp [gap, pt]

private def trigPoly {n : ℕ} (u : Fin n → ℂ) (t : ℝ) : ℂ :=
  ∑ i : Fin n, u i * Complex.exp (2 * Real.pi * (i.val : ℂ) * (t : ℂ) * Complex.I)

private lemma continuous_trigPoly {n : ℕ} (u : Fin n → ℂ) : Continuous (trigPoly u) := by
  unfold trigPoly
  fun_prop

private lemma star_exp_two_pi (m : ℕ) (t : ℝ) :
    star (Complex.exp (2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I)) =
      Complex.exp (-2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I) := by
  change starRingEnd ℂ (Complex.exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_natCast, Complex.conj_I]
  ring

private lemma coeff_average_sub_const {f : ℝ → ℂ} (hf_int : IntervalIntegrable f volume 0 1)
    {r : ℕ} (hr : 0 < r) (k : ℤ) :
    coeff (fun t => S_mo_110994.average f r t - coeff f 0) k =
      coeff f ((r : ℤ) * k) - (if k = 0 then coeff f 0 else 0) := by
  have h1 : IntervalIntegrable (fun t => S_mo_110994.average f r t * fourierExp k t) volume 0 1 :=
    (intervalIntegrable_average hf_int hr).mul_continuousOn (continuous_fourierExp k).continuousOn
  have h2 : IntervalIntegrable (fun t => coeff f 0 * fourierExp k t) volume 0 1 :=
    intervalIntegrable_const.mul_continuousOn (continuous_fourierExp k).continuousOn
  have hLHS : coeff (fun t => S_mo_110994.average f r t - coeff f 0) k =
      ∫ t in (0 : ℝ)..1, (S_mo_110994.average f r t * fourierExp k t - coeff f 0 * fourierExp k t) := by
    unfold coeff
    congr 1
    ext t
    simp [fourierExp, sub_mul]
  rw [hLHS, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  have hc1 : (∫ t in (0 : ℝ)..1, S_mo_110994.average f r t * fourierExp k t) = coeff f ((r : ℤ) * k) := by
    simpa [coeff, fourierExp] using coeff_average_eq hf_int hr k
  rw [hc1, integral_fourierExp k]
  split_ifs <;> simp

private lemma compressed_eq_integral {f : ℝ → ℂ} (hf_int : IntervalIntegrable f volume 0 1)
    {r : ℕ} (hr : 0 < r) {n : ℕ} (u v : Fin n → ℂ) :
    compressed f r u v =
      ∫ t in (0 : ℝ)..1, star (trigPoly u t) * (S_mo_110994.average f r t - coeff f 0) * trigPoly v t := by
  let g : ℝ → ℂ := fun t => S_mo_110994.average f r t - coeff f 0
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_average hf_int hr).sub intervalIntegrable_const
  have hexpand : ∀ t : ℝ, star (trigPoly u t) * (S_mo_110994.average f r t - coeff f 0) * trigPoly v t =
      ∑ i : Fin n, ∑ j : Fin n, (star (u i) * (g t * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t)) * v j := by
    intro t
    change star (trigPoly u t) * g t * trigPoly v t = _
    unfold trigPoly
    rw [star_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', star_exp_two_pi]
    have hexp : Complex.exp (-2 * Real.pi * (i.val : ℂ) * (t : ℂ) * Complex.I) *
        Complex.exp (2 * Real.pi * (j.val : ℂ) * (t : ℂ) * Complex.I) =
        fourierExp ((i.val : ℤ) - (j.val : ℤ)) t := by
      rw [← Complex.exp_add]
      unfold fourierExp
      congr 1
      push_cast
      ring
    calc
      star (u i) * Complex.exp (-2 * Real.pi * (i.val : ℂ) * (t : ℂ) * Complex.I) * g t *
          (v j * Complex.exp (2 * Real.pi * (j.val : ℂ) * (t : ℂ) * Complex.I))
        = star (u i) * (g t * (Complex.exp (-2 * Real.pi * (i.val : ℂ) * (t : ℂ) * Complex.I) *
            Complex.exp (2 * Real.pi * (j.val : ℂ) * (t : ℂ) * Complex.I))) * v j := by ring
      _ = star (u i) * (g t * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t) * v j := by rw [hexp]
  simp_rw [hexpand]
  have hint1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntervalIntegrable (fun t : ℝ => ∑ j : Fin n,
        (star (u i) * (g t * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t)) * v j) volume 0 1 := by
    intro i _
    have h : IntervalIntegrable (∑ j : Fin n, fun t : ℝ =>
        (star (u i) * (g t * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t)) * v j) volume 0 1 :=
      IntervalIntegrable.sum Finset.univ (fun j _ =>
        ((hg_int.mul_continuousOn
          (continuous_fourierExp ((i.val : ℤ) - (j.val : ℤ))).continuousOn).const_mul
            (star (u i))).mul_const (v j))
    have hfn : (fun t : ℝ => ∑ j : Fin n,
        (star (u i) * (g t * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t)) * v j) =
        ∑ j : Fin n, (fun t : ℝ =>
          (star (u i) * (g t * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t)) * v j) := by
      ext t; simp
    rwa [hfn]
  rw [intervalIntegral.integral_finsetSum hint1]
  unfold compressed
  refine Finset.sum_congr rfl fun i _ => ?_
  have hint2 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      IntervalIntegrable (fun t : ℝ =>
        (star (u i) * (g t * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t)) * v j) volume 0 1 := by
    intro j _
    exact ((hg_int.mul_continuousOn (continuous_fourierExp _).continuousOn).const_mul _).mul_const _
  rw [intervalIntegral.integral_finsetSum hint2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  congr 2
  have hc : (∫ t in (0 : ℝ)..1, g t * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t) =
      coeff g ((i.val : ℤ) - (j.val : ℤ)) := rfl
  rw [hc, coeff_average_sub_const hf_int hr]
  have hiff : ((i.val : ℤ) - (j.val : ℤ) = 0) ↔ i = j := by
    rw [sub_eq_zero, Int.natCast_inj, Fin.ext_iff]
  simp only [hiff]

private lemma integral_norm_sq_trigPoly {n : ℕ} (u : Fin n → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖trigPoly u t‖ ^ 2) = ∑ i : Fin n, ‖u i‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hleft : ((∫ t in (0 : ℝ)..1, ‖trigPoly u t‖ ^ 2 : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..1, ((‖trigPoly u t‖ ^ 2 : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal.symm
  rw [hleft]
  have hsq : ∀ t : ℝ, ((‖trigPoly u t‖ ^ 2 : ℝ) : ℂ) = star (trigPoly u t) * trigPoly u t := fun t => by
    change ((‖trigPoly u t‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (trigPoly u t) * trigPoly u t
    rw [Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hsq]
  have hexpand : ∀ t : ℝ, star (trigPoly u t) * trigPoly u t =
      ∑ i : Fin n, ∑ j : Fin n, (star (u i) * u j) * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t := by
    intro t
    unfold trigPoly
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', star_exp_two_pi]
    have hexp : Complex.exp (-2 * Real.pi * (i.val : ℂ) * (t : ℂ) * Complex.I) *
        Complex.exp (2 * Real.pi * (j.val : ℂ) * (t : ℂ) * Complex.I) =
        fourierExp ((i.val : ℤ) - (j.val : ℤ)) t := by
      rw [← Complex.exp_add]
      unfold fourierExp
      congr 1
      push_cast
      ring
    calc
      star (u i) * Complex.exp (-2 * Real.pi * (i.val : ℂ) * (t : ℂ) * Complex.I) *
          (u j * Complex.exp (2 * Real.pi * (j.val : ℂ) * (t : ℂ) * Complex.I))
        = (star (u i) * u j) * (Complex.exp (-2 * Real.pi * (i.val : ℂ) * (t : ℂ) * Complex.I) *
            Complex.exp (2 * Real.pi * (j.val : ℂ) * (t : ℂ) * Complex.I)) := by ring
      _ = (star (u i) * u j) * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t := by rw [hexp]
  simp_rw [hexpand]
  have hint_outer : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntervalIntegrable (fun t : ℝ => ∑ j : Fin n,
        (star (u i) * u j) * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t) volume 0 1 := by
    intro i _
    have h : IntervalIntegrable (∑ j : Fin n, fun t : ℝ =>
        (star (u i) * u j) * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t) volume 0 1 :=
      IntervalIntegrable.sum Finset.univ (fun j _ =>
        (continuous_const.mul (continuous_fourierExp ((i.val : ℤ) - (j.val : ℤ)))).intervalIntegrable 0 1)
    have hfn : (fun t : ℝ => ∑ j : Fin n,
        (star (u i) * u j) * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t) =
        ∑ j : Fin n, (fun t : ℝ =>
          (star (u i) * u j) * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t) := by
      ext t; simp
    rwa [hfn]
  rw [intervalIntegral.integral_finsetSum hint_outer]
  have hterm : ∀ i : Fin n,
      (∫ t in (0 : ℝ)..1, ∑ j : Fin n,
        (star (u i) * u j) * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t) =
      ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have hint_inner : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        IntervalIntegrable (fun t : ℝ =>
          (star (u i) * u j) * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t) volume 0 1 :=
      fun j _ => (continuous_const.mul (continuous_fourierExp _)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum hint_inner]
    have hinner : ∀ j : Fin n,
        (∫ t in (0 : ℝ)..1, (star (u i) * u j) * fourierExp ((i.val : ℤ) - (j.val : ℤ)) t) =
        if j = i then ((‖u i‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro j
      rw [intervalIntegral.integral_const_mul, integral_fourierExp]
      have hiff : ((i.val : ℤ) - (j.val : ℤ) = 0) ↔ j = i := by
        rw [sub_eq_zero, Int.natCast_inj, eq_comm, Fin.ext_iff]
      by_cases hij : j = i
      · subst hij
        have hz : (j.val : ℤ) - (j.val : ℤ) = 0 := sub_self _
        simp only [hz, ↓reduceIte, mul_one]
        change starRingEnd ℂ (u j) * u j = ((‖u j‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.conj_mul', Complex.ofReal_pow]
      · have hnz : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := fun h => hij (hiff.mp h)
        simp [hij, hnz]
    simp_rw [hinner]
    simp
  simp_rw [hterm]
  push_cast
  rfl

private lemma integral_mul_le_sqrt_mul_sqrt {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) :
    (∫ t in (0 : ℝ)..1, p t * q t) ≤
      Real.sqrt (∫ t in (0 : ℝ)..1, p t ^ 2) * Real.sqrt (∫ t in (0 : ℝ)..1, q t ^ 2) := by
  let A : ℝ := ∫ t in (0 : ℝ)..1, p t ^ 2
  let B : ℝ := ∫ t in (0 : ℝ)..1, q t ^ 2
  let C : ℝ := ∫ t in (0 : ℝ)..1, p t * q t
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
  have hquad : ∀ s : ℝ, 0 ≤ A - 2 * s * C + s ^ 2 * B := by
    intro s
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (p t - s * q t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
    have hexp : (fun t : ℝ => (p t - s * q t) ^ 2) =
        (fun t : ℝ => p t ^ 2 - 2 * s * (p t * q t) + s ^ 2 * q t ^ 2) := by
      ext t; ring
    have hp2 : IntervalIntegrable (fun t => p t ^ 2) volume 0 1 :=
      (hp.pow 2).intervalIntegrable 0 1
    have hq2 : IntervalIntegrable (fun t => q t ^ 2) volume 0 1 :=
      (hq.pow 2).intervalIntegrable 0 1
    have hpq : IntervalIntegrable (fun t => p t * q t) volume 0 1 :=
      (hp.mul hq).intervalIntegrable 0 1
    rw [hexp, intervalIntegral.integral_add (hp2.sub (hpq.const_mul _)) (hq2.const_mul _),
      intervalIntegral.integral_sub hp2 (hpq.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg
    exact hnonneg
  by_cases hB0 : B = 0
  · have hC0 : C ≤ 0 := by
      by_contra hCpos
      push Not at hCpos
      have h1 := hquad ((A + 1) / (2 * C))
      rw [hB0, mul_zero, add_zero] at h1
      have h2 : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by
        field_simp [hCpos.ne']
      linarith
    exact le_trans hC0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have h1 := hquad (C / B)
    have hC2 : C ^ 2 ≤ A * B := by
      have h2 : A - 2 * (C / B) * C + (C / B) ^ 2 * B = A - C ^ 2 / B := by
        field_simp [hBpos.ne']
        ring
      rw [h2] at h1
      have h3 : C ^ 2 / B ≤ A := by linarith
      exact (div_le_iff₀ hBpos).mp h3
    calc
      C ≤ Real.sqrt (A * B) := Real.le_sqrt_of_sq_le hC2
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

private lemma norm_compressed_le {f : ℝ → ℂ} (hf_int : IntervalIntegrable f volume 0 1)
    {B : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B)
    {r : ℕ} (hr : 0 < r) {n : ℕ} (u v : Fin n → ℂ) :
    ‖compressed f r u v‖ ≤
      gap f r * Real.sqrt (∑ i : Fin n, ‖u i‖ ^ 2) * Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) := by
  let g : ℝ → ℂ := fun t => S_mo_110994.average f r t - coeff f 0
  rw [compressed_eq_integral hf_int hr u v]
  have hint_norm : IntervalIntegrable (fun t => ‖star (trigPoly u t) * g t * trigPoly v t‖)
      volume 0 1 := by
    have hg_int : IntervalIntegrable g volume 0 1 :=
      (intervalIntegrable_average hf_int hr).sub intervalIntegrable_const
    have hcont : Continuous (fun t => star (trigPoly u t) * trigPoly v t) :=
      (continuous_star.comp (continuous_trigPoly u)).mul (continuous_trigPoly v)
    have heq : (fun t => ‖star (trigPoly u t) * g t * trigPoly v t‖) =
        (fun t => ‖(star (trigPoly u t) * trigPoly v t) * g t‖) := by
      ext t; congr 1; ring
    rw [heq]
    exact (hg_int.continuousOn_mul hcont.continuousOn).norm
  have hint_rhs : IntervalIntegrable (fun t => gap f r * (‖trigPoly u t‖ * ‖trigPoly v t‖))
      volume 0 1 :=
    (continuous_const.mul ((continuous_trigPoly u).norm.mul (continuous_trigPoly v).norm)).intervalIntegrable
      0 1
  calc
    ‖∫ t in (0 : ℝ)..1, star (trigPoly u t) * g t * trigPoly v t‖
      ≤ ∫ t in (0 : ℝ)..1, ‖star (trigPoly u t) * g t * trigPoly v t‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, gap f r * (‖trigPoly u t‖ * ‖trigPoly v t‖) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_norm hint_rhs ?_
      intro t ht
      rw [norm_mul, norm_mul, norm_star]
      have hg_le : ‖g t‖ ≤ gap f r := norm_average_sub_coeff_zero_le_gap hf_int hB hr ht
      calc
        ‖trigPoly u t‖ * ‖g t‖ * ‖trigPoly v t‖
          = ‖g t‖ * (‖trigPoly u t‖ * ‖trigPoly v t‖) := by ring
        _ ≤ gap f r * (‖trigPoly u t‖ * ‖trigPoly v t‖) :=
          mul_le_mul_of_nonneg_right hg_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = gap f r * ∫ t in (0 : ℝ)..1, ‖trigPoly u t‖ * ‖trigPoly v t‖ :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ gap f r * (Real.sqrt (∫ t in (0 : ℝ)..1, ‖trigPoly u t‖ ^ 2) *
          Real.sqrt (∫ t in (0 : ℝ)..1, ‖trigPoly v t‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (integral_mul_le_sqrt_mul_sqrt (continuous_trigPoly u).norm (continuous_trigPoly v).norm)
        (gap_nonneg hB hr)
    _ = gap f r * Real.sqrt (∑ i : Fin n, ‖u i‖ ^ 2) * Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) := by
      rw [integral_norm_sq_trigPoly u, integral_norm_sq_trigPoly v, mul_assoc]

private lemma gap_le_of_lipschitz {f : ℝ → ℂ} {r : ℕ} (hr : 0 < r) (L : ℝ)
    (hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖f x - f y‖ ≤ L * |x - y|) :
    gap f r ≤ L / (r : ℝ) := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hL : 0 ≤ L := by
    have h01 := hLip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    simpa using le_trans (norm_nonneg (f 0 - f 1)) h01
  have hosc : ∀ j : Fin r, S_mo_110994.oscillation f (pt r j.val) (pt r (j.val + 1)) ≤ L / (r : ℝ) := by
    intro j
    have hle : pt r j.val ≤ pt r (j.val + 1) := pt_mono hr (Nat.le_succ _)
    have hne : {d : ℝ | ∃ x ∈ Icc (pt r j.val) (pt r (j.val + 1)),
        ∃ y ∈ Icc (pt r j.val) (pt r (j.val + 1)), d = ‖f x - f y‖}.Nonempty :=
      ⟨0, pt r j.val, ⟨le_rfl, hle⟩, pt r j.val, ⟨le_rfl, hle⟩, by simp⟩
    refine csSup_le hne ?_
    rintro d ⟨x, hx, y, hy, rfl⟩
    have hx' := cell_subset hr j hx
    have hy' := cell_subset hr j hy
    have hxy : |x - y| ≤ (r : ℝ)⁻¹ := by
      rw [abs_sub_le_iff]
      have hdiff : pt r (j.val + 1) - pt r j.val = (r : ℝ)⁻¹ := by simp [pt, add_div]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hdiff]
    calc
      ‖f x - f y‖ ≤ L * |x - y| := hLip x hx' y hy'
      _ ≤ L * (r : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hxy hL
      _ = L / (r : ℝ) := (div_eq_mul_inv L (r : ℝ)).symm
  unfold gap
  have hpt1 : ∀ j : Fin r, (j.val : ℝ) / (r : ℝ) = pt r j.val := fun _ => rfl
  have hpt2 : ∀ j : Fin r, ((j.val : ℝ) + 1) / (r : ℝ) = pt r (j.val + 1) := fun j => by simp [pt]
  simp_rw [hpt1, hpt2]
  calc
    (∑ j : Fin r, oscillation f (pt r j.val) (pt r (j.val + 1))) / (r : ℝ)
      ≤ (∑ _j : Fin r, L / (r : ℝ)) / (r : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hosc j) hrR.le
    _ = L / (r : ℝ) := by
      simp [Finset.sum_const, hrR.ne']

end OMA.P_mo_110994

theorem OMA.solution : type_of% @OMA.S_mo_110994.main := by
  intro f _hf_per hf_int ⟨B, hB⟩ r hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun k => OMA.P_mo_110994.coeff_average_eq hf_int hr k
  · exact fun x hx => OMA.P_mo_110994.norm_average_sub_coeff_zero_le_gap hf_int hB hr hx
  · exact fun n u v => OMA.P_mo_110994.norm_compressed_le hf_int hB hr u v
  · exact fun L hLip => OMA.P_mo_110994.gap_le_of_lipschitz hr L hLip
