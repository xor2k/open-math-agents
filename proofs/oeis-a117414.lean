import OMAStatements.S_oeis_a117414

namespace OMA.S_oeis_a117414

open Finset
open scoped BigOperators Polynomial

private def aOp (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), A117411 n k * f k

private def binOp (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℚ) * f k

private def cosEntry (i k : ℕ) : ℚ :=
  (-(1 : ℚ)) ^ i * ((2 * i).choose (2 * k) : ℚ) * (-(1 : ℚ)) ^ k

private def cosOp (f : ℕ → ℚ) (i : ℕ) : ℚ :=
  ∑ k ∈ range (i + 1), cosEntry i k * f k

private theorem polynomial_binomial (p : ℚ[X]) (n : ℕ) :
    (p + 1) ^ n = ∑ i ∈ range (n + 1), Polynomial.C (n.choose i : ℚ) * p ^ i := by
  rw [add_pow]
  apply sum_congr rfl
  intro i hi
  simp [mul_comm]

private theorem coeff_binomial (p : ℚ[X]) (n j : ℕ) :
    ((p + 1) ^ n).coeff j =
      ∑ i ∈ range (n + 1), (n.choose i : ℚ) * (p ^ i).coeff j := by
  simpa only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    using congrArg (Polynomial.lcoeff ℚ j) (polynomial_binomial p n)

private theorem neg_one_pow_sub (i k : ℕ) (h : k ≤ i) :
    (-(1 : ℚ)) ^ i * (-(1 : ℚ)) ^ k = (-(1 : ℚ)) ^ (i - k) := by
  rw [← pow_add, show i + k = (i - k) + 2 * k by omega, pow_add, pow_mul]
  norm_num

/-- The factorization comes from the coefficient of `X^(2*k)` in
`(1 - (1 + X)^2)^n = (-1)^n * X^n * (X + 2)^n`. -/
private theorem entry_factorization (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ range (n + 1), (n.choose i : ℚ) * cosEntry i k) = A117411 n k := by
  let p : ℚ[X] := Polynomial.C (-1) * (1 + Polynomial.X) ^ 2
  have hp (i : ℕ) :
      (p ^ i).coeff (2 * k) = (-(1 : ℚ)) ^ i * ((2 * i).choose (2 * k) : ℚ) := by
    dsimp only [p]
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_one_add_X_pow]
  have hpoly : (p + 1) ^ n =
      Polynomial.C ((-(1 : ℚ)) ^ n) * (Polynomial.X ^ n * (Polynomial.X + Polynomial.C 2) ^ n) := by
    have h : p + 1 = Polynomial.C (-1) * (Polynomial.X * (Polynomial.X + Polynomial.C 2)) := by
      simp only [p, map_neg, map_one, map_ofNat]
      ring
    rw [h, mul_pow, mul_pow, ← Polynomial.C_pow]
  calc
    _ = ((p + 1) ^ n).coeff (2 * k) * (-(1 : ℚ)) ^ k := by
      rw [coeff_binomial, sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [hp, cosEntry]
      ring
    _ = _ := by
      rw [hpoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', A117411]
      by_cases h : n ≤ 2 * k
      · rw [if_pos h, Polynomial.coeff_X_add_C_pow,
          show n - (2 * k - n) = 2 * (n - k) by omega, ← Nat.choose_symm (show 2 * k - n ≤ n by omega),
          show n - (2 * k - n) = 2 * (n - k) by omega, pow_mul]
        calc
          _ = ((-(1 : ℚ)) ^ n * (-(1 : ℚ)) ^ k) *
                (((2 : ℚ) ^ 2) ^ (n - k) * (n.choose (2 * (n - k)) : ℚ)) := by ring
          _ = _ := by
            rw [neg_one_pow_sub n k hk, ← mul_assoc, ← mul_pow]
            norm_num
      · rw [if_neg h, Nat.choose_eq_zero_of_lt (show n < 2 * (n - k) by omega)]
        simp

private theorem cosOp_extend (f : ℕ → ℚ) {i n : ℕ} (hi : i ≤ n) :
    cosOp f i = ∑ k ∈ range (n + 1), cosEntry i k * f k := by
  unfold cosOp
  apply sum_subset (range_mono (Nat.succ_le_succ hi))
  intro k _ hki
  rw [mem_range] at hki
  simp [cosEntry, Nat.choose_eq_zero_of_lt (show 2 * i < 2 * k by omega)]

private theorem aOp_factorization (f : ℕ → ℚ) : aOp f = binOp (cosOp f) := by
  funext n
  unfold aOp binOp
  symm
  calc
    _ = ∑ i ∈ range (n + 1), ∑ k ∈ range (n + 1),
          ((n.choose i : ℚ) * cosEntry i k) * f k := by
      apply sum_congr rfl
      intro i hi
      rw [cosOp_extend f (mem_range_succ_iff.mp hi), mul_sum]
      simp only [mul_assoc]
    _ = ∑ k ∈ range (n + 1), (∑ i ∈ range (n + 1),
          (n.choose i : ℚ) * cosEntry i k) * f k := by rw [sum_comm]; simp only [sum_mul]
    _ = _ := sum_congr rfl fun k hk => by rw [entry_factorization n k (mem_range_succ_iff.mp hk)]

private noncomputable def scaled (F : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (2 * n).factorial * PowerSeries.coeff (2 * n) F

private theorem cos_coeff_even (n : ℕ) :
    PowerSeries.coeff (2 * n) (PowerSeries.cos ℚ) = (-(1 : ℚ)) ^ n / (2 * n).factorial := by
  simp [PowerSeries.cos, Nat.even_iff]

private theorem cos_coeff_odd (m : ℕ) (hm : ¬ Even m) :
    PowerSeries.coeff m (PowerSeries.cos ℚ) = 0 := by
  simp [PowerSeries.cos, hm]

private theorem factorial_convolution (n k : ℕ) (hk : k ≤ n) :
    ((2 * n).factorial : ℚ) * ((-(1 : ℚ)) ^ (n - k) / (2 * (n - k)).factorial) =
      cosEntry n k * (2 * k).factorial := by
  rw [cosEntry, mul_assoc ((-(1 : ℚ)) ^ n), mul_comm
      (((2 * n).choose (2 * k) : ℚ)) ((-(1 : ℚ)) ^ k), ← mul_assoc ((-(1 : ℚ)) ^ n),
    neg_one_pow_sub n k hk, Nat.cast_choose ℚ (show 2 * k ≤ 2 * n by omega),
    show 2 * n - 2 * k = 2 * (n - k) by omega]
  have h₁ : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
  have h₂ : ((2 * (n - k)).factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- On the even exponential coefficients, the cosine factor acts by multiplication
by the formal cosine series. -/
private theorem cosOp_scaled (F : PowerSeries ℚ) : cosOp (scaled F) = scaled (PowerSeries.cos ℚ * F) := by
  classical
  funext n
  unfold cosOp
  simp only [scaled, PowerSeries.coeff_mul, mul_sum]
  let S := (antidiagonal (2 * n)).filter (fun a : ℕ × ℕ => Even a.1)
  have hsum : ∑ a ∈ S, ((2 * n).factorial : ℚ) *
      (PowerSeries.coeff a.1 (PowerSeries.cos ℚ) * PowerSeries.coeff a.2 F) =
      ∑ a ∈ antidiagonal (2 * n), ((2 * n).factorial : ℚ) *
      (PowerSeries.coeff a.1 (PowerSeries.cos ℚ) * PowerSeries.coeff a.2 F) := by
    refine sum_subset (filter_subset _ _) ?_
    intro a ha h
    have hodd : ¬ Even a.1 := fun he => h (mem_filter.mpr ⟨ha, he⟩)
    simp [cos_coeff_odd _ hodd]
  rw [← hsum]
  refine sum_nbij' (fun k : ℕ => (2 * (n - k), 2 * k)) (fun a : ℕ × ℕ => a.2 / 2)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hkn := mem_range_succ_iff.mp hk
    simp [S, Nat.even_iff, show 2 * (n - k) + 2 * k = 2 * n by omega]
  · rintro ⟨a, b⟩ hab
    have hs : a + b = 2 * n := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hab).1
    rw [mem_range]
    omega
  · intro k _
    omega
  · rintro ⟨a, b⟩ hab
    have hs : a + b = 2 * n := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hab).1
    have he : a % 2 = 0 := Nat.even_iff.mp (mem_filter.mp hab).2
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro k hk
    simp only [cos_coeff_even, ← mul_assoc, factorial_convolution n k (mem_range_succ_iff.mp hk)]

private theorem cos_mul_sec : PowerSeries.cos ℚ * sec = 1 := by
  unfold sec
  apply PowerSeries.mul_inv_cancel
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h : PowerSeries.coeff 0 (PowerSeries.cos ℚ) = 1 := by simpa using cos_coeff_even 0
  rw [h]
  norm_num

/-- The series before division by cosine in column `j` has normalized coefficient
`[X^j](X - 1)^n` in even degree `2*n`. -/
private noncomputable def columnSeries (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if Even m then
    (((Polynomial.X - 1 : ℚ[X]) ^ (m / 2)).coeff j) / m.factorial else 0

private theorem scaled_columnSeries (j n : ℕ) :
    scaled (columnSeries j) n = (((Polynomial.X - 1 : ℚ[X]) ^ n).coeff j) := by
  simp only [scaled, columnSeries, PowerSeries.coeff_mk, Nat.even_iff,
    Nat.mul_mod_right, if_pos, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have h : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  field_simp

private theorem columnSeries_binOp (j n : ℕ) :
    binOp (scaled (columnSeries j)) n = if n = j then 1 else 0 := by
  unfold binOp
  simp_rw [scaled_columnSeries, ← coeff_binomial]
  simp [Polynomial.coeff_X_pow, eq_comm]

private theorem aOp_sec_mul (F : PowerSeries ℚ) :
    aOp (scaled (sec * F)) = binOp (scaled F) := by
  rw [aOp_factorization, cosOp_scaled, ← mul_assoc, cos_mul_sec, one_mul]

private theorem aOp_diagonal (f : ℕ → ℚ) (n : ℕ) :
    aOp f n = (∑ k ∈ range n, A117411 n k * f k) + f n := by
  simp [aOp, sum_range_succ, A117411]

private theorem aOp_injective : Function.Injective aOp := by
  intro f g h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := congrFun h n
    rw [aOp_diagonal, aOp_diagonal] at hn
    have hsum : (∑ k ∈ range n, A117411 n k * f k) =
        ∑ k ∈ range n, A117411 n k * g k :=
      sum_congr rfl fun k hk => by rw [ih k (mem_range.mp hk)]
    rw [hsum] at hn
    exact add_left_cancel hn

private theorem inverse_vanishes {T : ℕ → ℕ → ℚ} (hT : IsInverse T) (n j : ℕ) (hnj : n < j) :
    T n j = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : aOp (fun k => T k j) n = 0 := by
      simpa only [aOp, if_neg hnj.ne] using hT n j
    rw [aOp_diagonal, sum_eq_zero, zero_add] at hn
    · exact hn
    · intro k hk
      rw [ih k (mem_range.mp hk) ((mem_range.mp hk).trans hnj), mul_zero]

private theorem row_sums_image {T : ℕ → ℕ → ℚ} (hT : IsInverse T) :
    aOp (fun n => ∑ j ∈ range (n + 1), T n j) = fun _ => 1 := by
  funext n
  have hext (k : ℕ) (hk : k ∈ range (n + 1)) :
      (∑ j ∈ range (k + 1), T k j) = ∑ j ∈ range (n + 1), T k j := by
    refine sum_subset (range_mono (Nat.succ_le_succ (mem_range_succ_iff.mp hk))) ?_
    intro j _ hj
    exact inverse_vanishes hT k j (by rw [mem_range] at hj; omega)
  calc
    _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1), A117411 n k * T k j := by
      apply sum_congr rfl
      intro k hk
      dsimp only
      rw [hext k hk, mul_sum]
    _ = ∑ j ∈ range (n + 1), (if n = j then 1 else (0 : ℚ)) := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => hT n j
    _ = 1 := by
      rw [sum_eq_single_of_mem n (mem_range_succ_iff.mpr le_rfl)]
      · simp
      · intro j _ hj
        simp [hj.symm]

private theorem sec_image : aOp A000364 = fun _ => 1 := by
  have h : aOp A000364 = binOp (scaled 1) := by
    have h := aOp_sec_mul 1
    rwa [mul_one] at h
  rw [h]
  funext n
  unfold binOp
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ n))]
  · simp [scaled]
  · intro j _ hj
    simp [scaled, PowerSeries.coeff_one, show 2 * j ≠ 0 by omega]

private theorem sin_coeff_even (n : ℕ) : PowerSeries.coeff (2 * n) (PowerSeries.sin ℚ) = 0 := by
  simp [PowerSeries.sin, Nat.even_iff]

private theorem sin_coeff_odd (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (PowerSeries.sin ℚ) =
      (-(1 : ℚ)) ^ n / (2 * n + 1).factorial := by
  have he : ¬ Even (2 * n + 1) := by rw [Nat.even_iff]; omega
  simp [PowerSeries.sin, he, show (2 * n + 1) / 2 = n by omega]

private theorem sec_coeff_odd (m : ℕ) (hm : ¬ Even m) : PowerSeries.coeff m sec = 0 := by
  let r := PowerSeries.rescale (-(1 : ℚ))
  have hc : r (PowerSeries.cos ℚ) = PowerSeries.cos ℚ := by
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (PowerSeries.rescale (-(1 : ℚ)) (PowerSeries.cos ℚ)) = _
    rw [PowerSeries.coeff_rescale]
    by_cases hn : Even n
    · simp [hn.neg_pow (1 : ℚ)]
    · simp [cos_coeff_odd n hn]
  have hs : r sec = sec := by
    have hp := congrArg r cos_mul_sec
    rw [map_mul, hc, map_one] at hp
    calc
      r sec = (sec * PowerSeries.cos ℚ) * r sec := by
        rw [mul_comm sec, cos_mul_sec, one_mul]
      _ = sec := by rw [mul_assoc, hp, mul_one]
  have h := congrArg (PowerSeries.coeff m) hs
  change PowerSeries.coeff m (PowerSeries.rescale (-(1 : ℚ)) sec) = _ at h
  rw [PowerSeries.coeff_rescale, (Nat.not_even_iff_odd.mp hm).neg_pow (1 : ℚ), one_pow] at h
  linarith

private theorem coeff_X_mul_succ (F : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.X * F) = PowerSeries.coeff m F := by
  simpa only [pow_one] using PowerSeries.coeff_X_pow_mul F 1 m

private theorem coeff_X_sq_mul_succ_succ (F : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 1 + 1) (PowerSeries.X ^ 2 * F) = PowerSeries.coeff m F := by
  simpa only [Nat.add_assoc] using PowerSeries.coeff_X_pow_mul F 2 m

private theorem cast_factorial_step (m : ℕ) :
    ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
  simp [Nat.factorial_succ]

private theorem choose_two_succ (m : ℕ) :
    ((m + 1).choose 2 : ℚ) = ((m : ℚ) + 1) * m / 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_one_right, ih]
    push_cast
    ring

private noncomputable def columnOneNumerator : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.X * PowerSeries.sin ℚ)

private noncomputable def columnTwoNumerator : PowerSeries ℚ :=
  PowerSeries.C (1 / 8 : ℚ) * (PowerSeries.X * PowerSeries.sin ℚ - PowerSeries.X ^ 2 * PowerSeries.cos ℚ)

private theorem column_one_numerator : scaled columnOneNumerator = scaled (columnSeries 1) := by
  funext n
  rw [scaled_columnSeries, sub_eq_add_neg, ← Polynomial.C_1, ← map_neg, Polynomial.coeff_X_add_C_pow]
  cases n with
  | zero => simp [scaled, columnOneNumerator, PowerSeries.coeff_zero_X_mul]
  | succ m =>
    have hfac : ((2 * m + 1).factorial : ℚ) ≠ 0 := by positivity
    simp only [scaled, columnOneNumerator, PowerSeries.coeff_C_mul]
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, coeff_X_mul_succ, sin_coeff_odd,
      cast_factorial_step, Nat.choose_one_right, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

private theorem column_two_numerator : scaled columnTwoNumerator = scaled (columnSeries 2) := by
  funext n
  rw [scaled_columnSeries, sub_eq_add_neg, ← Polynomial.C_1, ← map_neg, Polynomial.coeff_X_add_C_pow]
  cases n with
  | zero => simp [scaled, columnTwoNumerator]
  | succ m =>
    have hfac : ((2 * m).factorial : ℚ) ≠ 0 := by positivity
    have hm : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
    simp only [scaled, columnTwoNumerator, PowerSeries.coeff_C_mul, map_sub]
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, coeff_X_mul_succ, sin_coeff_odd,
      coeff_X_sq_mul_succ_succ, cos_coeff_even, cast_factorial_step (2 * m + 1),
      cast_factorial_step (2 * m), choose_two_succ]
    push_cast
    cases m with
    | zero => norm_num
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ]
      push_cast at *
      field_simp
      ring

private theorem column_one_series : A024255 = scaled (sec * columnOneNumerator) := by
  have heq : sec * columnOneNumerator =
      PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.X * tan) := by
    unfold columnOneNumerator tan
    ring
  rw [heq]
  funext n
  cases n with
  | zero => simp [A024255, scaled, PowerSeries.coeff_zero_X_mul]
  | succ m =>
    have he : ¬ Even (2 * m + 1) := by rw [Nat.even_iff]; omega
    simp only [A024255, Nat.succ_ne_zero, if_false, A000111, scaled, map_add,
      PowerSeries.coeff_C_mul]
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, sec_coeff_odd _ he, zero_add,
      show 2 * (m + 1) = 2 * m + 1 + 1 by omega, coeff_X_mul_succ, cast_factorial_step (2 * m + 1)]
    push_cast
    ring

private theorem column_two_series : A117415 = scaled (sec * columnTwoNumerator) := by
  have heq : sec * columnTwoNumerator =
      PowerSeries.C (1 / 8 : ℚ) * (PowerSeries.X * tan - PowerSeries.X ^ 2) := by
    unfold columnTwoNumerator tan
    rw [mul_left_comm, mul_sub, mul_left_comm sec, mul_left_comm sec,
      mul_comm sec (PowerSeries.cos ℚ), cos_mul_sec, mul_one, mul_comm sec (PowerSeries.sin ℚ)]
  rw [heq]
  rfl

end OMA.S_oeis_a117414

open OMA.S_oeis_a117414 in
theorem OMA.solution : type_of% @OMA.S_oeis_a117414.main := by
  refine ⟨⟨fun n j => scaled (sec * columnSeries j) n, ?_⟩, ?_⟩
  · intro n j
    change aOp (scaled (sec * columnSeries j)) n = _
    rw [aOp_sec_mul, columnSeries_binOp]
  · intro T hT
    refine ⟨?_, ?_, ?_⟩
    · exact congrFun (aOp_injective ((row_sums_image hT).trans sec_image.symm))
    · have h : aOp (fun n => T n 1) = aOp A024255 := by
        rw [column_one_series, aOp_sec_mul, column_one_numerator]
        funext n
        exact (hT n 1).trans (columnSeries_binOp 1 n).symm
      exact congrFun (aOp_injective h)
    · have h : aOp (fun n => T n 2) = aOp A117415 := by
        rw [column_two_series, aOp_sec_mul, column_two_numerator]
        funext n
        exact (hT n 2).trans (columnSeries_binOp 2 n).symm
      exact congrFun (aOp_injective h)
