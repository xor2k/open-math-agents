import OMAStatements.S_mo_422337

open scoped BigOperators Topology

namespace OMA.Mo422337

open OMA.S_mo_422337

private lemma coeff_eq_zero_of_lt (n k j : ℕ) (h : k < j) : coeff n k j = 0 := by
  induction k generalizing j with
  | zero => simp [coeff, Nat.ne_of_gt h]
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [coeff, ih (j + 1) (by omega), ih j (by omega), mul_zero, add_zero]

private lemma coeff_sum_step {R : Type*} [CommRing R] (n k : ℕ) (b : ℕ → R) :
    ∑ j ∈ Finset.range (k + 2), (coeff n (k + 1) j : R) * b j =
      ∑ j ∈ Finset.range (k + 1), (coeff n k j : R) *
        ((1 + (n : R) * (j : R) - (k : R) * ((n : R) - 1)) * b j + b (j + 1)) := by
  let a (j : ℕ) : R := 1 + (n : R) * (j : R) - (k : R) * ((n : R) - 1)
  let c (j : ℕ) : R := coeff n k j
  let d (j : ℕ) : R := coeff n (k + 1) j
  have hc : c (k + 1) = 0 := by simp [c, coeff_eq_zero_of_lt n k (k + 1)]
  have hd0 : d 0 = a 0 * c 0 := by simp [a, c, d, coeff]
  have hds (j : ℕ) : d (j + 1) = a (j + 1) * c (j + 1) + c j := by
    simp [a, c, d, coeff]
  change ∑ j ∈ Finset.range (k + 2), d j * b j =
    ∑ j ∈ Finset.range (k + 1), c j * (a j * b j + b (j + 1))
  symm
  calc
    _ = (∑ j ∈ Finset.range (k + 1), (a j * c j) * b j) +
          ∑ j ∈ Finset.range (k + 1), c j * b (j + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ j ∈ Finset.range (k + 2), (a j * c j) * b j) +
          ∑ j ∈ Finset.range (k + 1), c j * b (j + 1) := by
      rw [Finset.sum_range_succ (f := fun j => (a j * c j) * b j) (n := k + 1), hc]
      simp
    _ = _ := by
      rw [Finset.sum_range_succ' (f := fun j => (a j * c j) * b j) (n := k + 1),
        Finset.sum_range_succ' (f := fun j => d j * b j) (n := k + 1), hd0]
      rw [add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hds, add_mul]

private lemma gaugeBasis_hasDerivAt {m : ℝ} (hm : 0 < m) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => m * gaugeBasis m f k j y)
      (gaugeLinearFactor m k j * gaugeBasis m f (k + 1) j x +
        gaugeBasis m f (k + 1) (j + 1) x) x := by
  let p : ℝ := (m + 1) / m
  have hp : (m / (m + 1)) * p = 1 := by
    dsimp [p]
    field_simp [hm.ne', (show 0 < m + 1 by positivity).ne']
  have hz : HasDerivAt (gaugeCoordinate m) (x ^ (p - 1)) x := by
    refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul
      (m / (m + 1))).congr_deriv ?_
    rw [← mul_assoc, hp, one_mul]
  have hf' : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f (gaugeCoordinate m x))
      (gaugeCoordinate m x) := by
    rw [iteratedDeriv_succ]
    exact ((contDiff_iff_iteratedDeriv.mp hf).2 j (by simp) _).hasDerivAt
  have he₁ : gaugeExponent m (k + 1) j = gaugeExponent m k j - 1 := by
    simp only [gaugeExponent, Nat.cast_add, Nat.cast_one]
    ring
  have he₂ : gaugeExponent m (k + 1) (j + 1) = gaugeExponent m k j + (p - 1) := by
    simp only [gaugeExponent, Nat.cast_add, Nat.cast_one, p]
    ring
  have ha : gaugeLinearFactor m k j = m * gaugeExponent m k j := by
    unfold gaugeLinearFactor gaugeExponent
    field_simp [hm.ne']
  have hb := ((Real.hasDerivAt_rpow_const (p := gaugeExponent m k j) (Or.inl hx.ne')).const_mul
    (m ^ j)).mul (hf'.comp x hz)
  refine (hb.const_mul m).congr_deriv ?_
  simp only [gaugeBasis, he₁, he₂, Real.rpow_add hx, pow_succ, ha, Function.comp_apply]
  ring

private lemma gauge_derivatives (n : ℕ) (hn : 2 ≤ n) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) (x : ℝ) (hx : 0 < x) :
    let m : ℝ := (n : ℝ) - 1
    m ^ k * iteratedDeriv k (gaugeBasis m f 0 0) x =
      ∑ j ∈ Finset.range (k + 1), (coeff n k j : ℝ) * gaugeBasis m f k j x := by
  let m : ℝ := (n : ℝ) - 1
  have hm : 0 < m := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [m]
    linarith
  change m ^ k * iteratedDeriv k (gaugeBasis m f 0 0) x =
    ∑ j ∈ Finset.range (k + 1), (coeff n k j : ℝ) * gaugeBasis m f k j x
  induction k generalizing x with
  | zero => simp [coeff]
  | succ k ih =>
    have hsum : HasDerivAt
        (fun y => ∑ j ∈ Finset.range (k + 1), (coeff n k j : ℝ) * (m * gaugeBasis m f k j y))
        (∑ j ∈ Finset.range (k + 1), (coeff n k j : ℝ) *
          (gaugeLinearFactor m k j * gaugeBasis m f (k + 1) j x +
            gaugeBasis m f (k + 1) (j + 1) x)) x :=
      HasDerivAt.fun_sum fun j _ => (gaugeBasis_hasDerivAt hm hf k j hx).const_mul _
    have heq : (fun y => m ^ (k + 1) * iteratedDeriv k (gaugeBasis m f 0 0) y) =ᶠ[𝓝 x]
        (fun y => ∑ j ∈ Finset.range (k + 1), (coeff n k j : ℝ) * (m * gaugeBasis m f k j y)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      calc
        _ = m * (m ^ k * iteratedDeriv k (gaugeBasis m f 0 0) y) := by
          rw [pow_succ', mul_assoc]
        _ = _ := by
          rw [ih y hy, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    rw [iteratedDeriv_succ, ← deriv_const_mul_field,
      (hsum.congr_of_eventuallyEq heq).deriv, coeff_sum_step]
    have hn' : m + 1 = (n : ℝ) := by dsimp [m]; ring
    simp only [gaugeLinearFactor, hn', mul_comm m (k : ℝ)]
    rfl

private lemma symbol_sum (n k : ℕ) (t : ℤ) :
    symbol n k t =
      ∑ j ∈ Finset.range (k + 1), coeff n k j * ((n : ℤ) ^ j * falling t j) := by
  induction k with
  | zero => simp [symbol, coeff, falling]
  | succ k ih =>
    have hstep := coeff_sum_step n k (fun j => (n : ℤ) ^ j * falling t j)
    simp only [Int.cast_id] at hstep
    rw [symbol, Finset.prod_range_succ, ← symbol, ih, hstep, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [show falling t (j + 1) = falling t j * (t - (j : ℤ)) from Finset.prod_range_succ _ _, pow_succ]
    ring

private lemma falling_nat (i j : ℕ) :
    falling (i : ℤ) j = (j.factorial : ℤ) * (i.choose j : ℤ) := by
  by_cases h : j ≤ i
  · rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, falling, Nat.cast_prod]
    exact Finset.prod_congr rfl fun a ha =>
      (Nat.cast_sub (show a ≤ i from (Finset.mem_range.mp ha).le.trans h)).symm
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, falling]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega) : i ∈ Finset.range j) (sub_self _)

private lemma coeff_forward_diff (n k r : ℕ) (hr : r ≤ k) :
    (fwdDiff (1 : ℕ))^[r] (fun i : ℕ => symbol n k (i : ℤ)) 0 =
      (n : ℤ) ^ r * (r.factorial : ℤ) * coeff n k r := by
  have heq : (fun i : ℕ => symbol n k (i : ℤ)) =
      ∑ j ∈ Finset.range (k + 1), ((n : ℤ) ^ j * (j.factorial : ℤ) * coeff n k j) •
        (fun i : ℕ => (i.choose j : ℤ)) := by
    funext i
    rw [symbol_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [falling_nat]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, fwdDiff_iter_finsetSum, Finset.sum_apply]
  -- The r-th difference at zero annihilates every binomial basis element except the r-th.
  simp only [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_choose_zero, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · exact fun h => (h (Finset.mem_range.mpr (by omega))).elim

private lemma coeff_formula (n k r : ℕ) (hr : r ≤ k) :
    (n : ℤ) ^ r * (r.factorial : ℤ) * coeff n k r =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r,
        (r.choose ij.1 : ℤ) * ((-1) ^ ij.2 * symbol n k (ij.1 : ℤ)) := by
  rw [← coeff_forward_diff n k r hr, fwdDiff_iter_eq_sum_shift,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_eq_mul, mul_left_comm, mul_assoc]

end OMA.Mo422337

open OMA.S_mo_422337 in
theorem OMA.solution : type_of% @OMA.S_mo_422337.main := by
  refine ⟨OMA.Mo422337.gauge_derivatives, OMA.Mo422337.coeff_formula, ?_⟩
  norm_num [airyCoefficient, coeff]
