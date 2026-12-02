import OMAStatements.S_mo_38790

open OMA.S_mo_38790

namespace OMA.S_mo_38790

private theorem coeff_bounds (k : ℕ) (n : ℤ) : 0 ≤ coeff k n ∧ coeff k n ≤ 1 := by
  induction k generalizing n with
  | zero =>
    rw [coeff]
    split <;> norm_num
  | succ k ih =>
    obtain ⟨hp₀, hp₁⟩ := ih (n + 1)
    obtain ⟨hm₀, hm₁⟩ := ih (n - 1)
    rw [coeff]
    constructor
    · exact div_nonneg (mul_nonneg (by positivity) (add_nonneg hp₀ hm₀)) (by positivity)
    · apply (div_le_iff₀ (by positivity)).2
      calc
        _ ≤ ((k : ℝ) + 1) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := by nlinarith [sq_nonneg (n : ℝ)]

private theorem coeff_even (k : ℕ) (n : ℤ) : coeff k (-n) = coeff k n := by
  induction k generalizing n with
  | zero => simp [coeff]
  | succ k ih =>
    rw [coeff, coeff, show -n + 1 = -(n - 1) by ring, show -n - 1 = -(n + 1) by ring,
      ih, ih, Int.cast_neg, neg_sq, add_comm (coeff k (n - 1))]

private theorem norm_term_le {a : ℕ → ℝ} {k : ℕ} (ha : 0 ≤ a k ∧ a k ≤ 1)
    {t R : ℝ} (ht : |t| ≤ R) : ‖term a k t‖ ≤ R ^ k / (k.factorial : ℝ) := by
  rw [term, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg ha.1,
    abs_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ))]
  calc
    _ ≤ (1 / (k.factorial : ℝ)) * R ^ k :=
      mul_le_mul (div_le_div_of_nonneg_right ha.2 (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity) (by positivity)
    _ = _ := by ring

private theorem summable_term {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (t : ℝ) :
    Summable (fun k => term a k t) :=
  (Real.summable_pow_div_factorial |t|).of_norm_bounded fun k => norm_term_le (ha k) le_rfl

private noncomputable def series (n : ℤ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun k => coeff k n / (k.factorial : ℝ))

-- adapted from `coefficient_radius` in proofs/oeis-a263979.R1.H2.R1.H2.R1.H2.R1.H4.lean
private theorem series_radius (n : ℤ) : (series n).radius = ⊤ := by
  apply (series n).radius_eq_top_of_summable_norm
  intro r
  have h := Real.summable_pow_div_factorial (r : ℝ)
  apply h.of_norm_bounded
  intro k
  rw [series, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_norm, ← norm_mul]
  exact norm_term_le (a := (coeff · n)) (coeff_bounds k n) (abs_of_nonneg r.coe_nonneg).le

private theorem series_sum (n : ℤ) : (series n).sum = solution n := by
  funext t
  apply tsum_congr
  intro k
  rw [series, FormalMultilinearSeries.ofScalars_apply_eq, term, smul_eq_mul]

-- adapted from `series_analytic` in proofs/oeis-a263979.R1.H2.R1.H2.R1.H2.R1.H4.lean
private theorem solution_analytic (n : ℤ) (t : ℝ) : AnalyticAt ℝ (solution n) t := by
  rw [← series_sum]
  have hr : 0 < (series n).radius := by simp [series_radius]
  exact ((series n).hasFPowerSeriesOnBall hr).analyticAt_of_mem (by simp [series_radius])

private theorem solution_split (n : ℤ) (t : ℝ) :
    solution n t = coeff 0 n + ∑' k, term (coeff · n) (k + 1) t := by
  unfold solution
  simpa [term] using (summable_term (fun k => coeff_bounds k n) t).tsum_eq_zero_add

private theorem hasDerivAt_term_succ (n : ℤ) (k : ℕ) (t : ℝ) :
    HasDerivAt (term (coeff · n) (k + 1)) (term (fun j => coeff (j + 1) n) k t) t := by
  apply ((hasDerivAt_pow (k + 1) t).const_mul
    (coeff (k + 1) n / ((k + 1).factorial : ℝ))).congr_deriv
  simp only [term, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

-- adapted from `derivative` in proofs/oeis-a111495.lean
private theorem solution_deriv (n : ℤ) (t : ℝ) :
    deriv (solution n) t = ∑' k, term (fun k => coeff (k + 1) n) k t := by
  let R := |t| + 1
  have hr : 0 < R := by dsimp [R]; positivity
  have h0 : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨neg_lt_zero.mpr hr, hr⟩
  have ht : t ∈ Set.Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith)
  have hsum := (summable_nat_add_iff 1).2 (summable_term (fun k => coeff_bounds k n) 0)
  have hd := hasDerivAt_tsum_of_isPreconnected
    (Real.summable_pow_div_factorial R) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_term_succ n k y)
    (fun k y hy => norm_term_le (a := fun j => coeff (j + 1) n)
      (coeff_bounds (k + 1) n) (abs_lt.mpr hy).le)
    h0 hsum ht
  have hs : solution n = fun y => coeff 0 n + ∑' k, term (coeff · n) (k + 1) y :=
    funext (solution_split n)
  rw [hs]
  exact (hd.const_add _).deriv

private theorem term_balance (n : ℤ) (k : ℕ) (t : ℝ) :
    (n : ℝ)^2 * term (coeff · n) (k + 1) t + t * term (fun j => coeff (j + 1) n) k t =
      t / 2 * (term (coeff · (n + 1)) k t + term (coeff · (n - 1)) k t) := by
  have hrec : ((k : ℝ) + 1 + (n : ℝ)^2) * coeff (k + 1) n =
      ((k : ℝ) + 1) * (coeff k (n + 1) + coeff k (n - 1)) / 2 := by
    rw [coeff]
    have h : 0 < (k : ℝ) + 1 + (n : ℝ)^2 := by positivity
    field_simp [h.ne']
  simp only [term, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp at hrec ⊢
  linear_combination t ^ k * t * hrec

private theorem solution_eq (n : ℤ) (t : ℝ) :
    (n : ℝ)^2 * solution n t + t * deriv (solution n) t =
      t / 2 * (solution (n + 1) t + solution (n - 1) t) := by
  have hzero : (n : ℝ)^2 * coeff 0 n = 0 := by
    by_cases hn : n = 0 <;> simp [coeff, hn]
  rw [solution_split n t, solution_deriv, mul_add, hzero, zero_add]
  have hs (m : ℤ) :
      HasSum (fun k => term (coeff · m) k t) (solution m t) :=
    (summable_term (fun k => coeff_bounds k m) t).hasSum
  have htail := ((summable_nat_add_iff 1).2 (hs n).summable).hasSum
  have hd := (summable_term (a := fun j => coeff (j + 1) n)
    (fun k => coeff_bounds (k + 1) n) t).hasSum
  have hl := (htail.mul_left ((n : ℝ)^2)).add (hd.mul_left t)
  have hr := ((hs (n + 1)).add (hs (n - 1))).mul_left (t / 2)
  exact hl.tsum_eq.symm.trans ((tsum_congr (term_balance n · t)).trans hr.tsum_eq)

end OMA.S_mo_38790

theorem OMA.solution : type_of% @OMA.S_mo_38790.main := by
  refine ⟨OMA.S_mo_38790.solution, fun n => ⟨?_, fun t _ => ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · rw [solution_split]
    simp [term, coeff]
  · exact (summable_term (fun k => coeff_bounds k n) t).hasSum
  · exact solution_analytic n t
  · unfold OMA.S_mo_38790.solution
    exact tsum_congr fun k => by rw [term, term, coeff_even]
  · exact solution_eq n t
