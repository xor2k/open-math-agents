import OMAStatements.S_mo_364230

open OMA.S_mo_364230
open LaurentPolynomial

namespace OMA.P364230

theorem count_T (q : ℚˣ) (n : ℤ) : count q (T n) = (q : ℚ) ^ n := by
  unfold count
  rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]

theorem dual_T (b : ℤ) : dual (T b : KTate) = T (-b) := by
  unfold dual
  exact LaurentPolynomial.invert_T b

theorem T_mul_dual (b : ℤ) : (T b : KTate) * dual (T b) = 1 := by
  rw [dual_T, ← T_add, add_neg_cancel, T_zero]

theorem T_inj {i j : ℤ} (h : (T i : KTate) = T j) : i = j := by
  have h2 : (0 : ℚ) < 2 := by norm_num
  have h1 := congrArg (count (Units.mk0 (2 : ℚ) two_ne_zero)) h
  rw [count_T, count_T, Units.val_mk0] at h1
  exact zpow_right_injective₀ h2 (by norm_num) h1

end OMA.P364230

open OMA.P364230

theorem OMA.solution : type_of% @OMA.S_mo_364230.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    ext n
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
    cases n with
    | zero =>
      simp [Zmot, T_zero]
    | succ n =>
      have h1 : a * ((n + 1 : ℕ) : ℤ) = a + a * (n : ℤ) := by push_cast; ring
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [Zmot, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      rw [h1, T_add, sub_self]
      simp
  · intro a α
    constructor
    · intro h
      have h1 : T a * α = 1 := (sub_eq_zero.1 h).symm
      calc α = T (-a) * (T a * α) := by
            rw [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
        _ = T (-a) := by rw [h1, mul_one]
    · rintro rfl
      rw [← T_add, add_neg_cancel, T_zero, sub_self]
  · intro b i
    rw [T_mul_dual, ← T_zero]
    constructor
    · intro h
      exact (T_inj h).symm
    · rintro rfl
      rfl
  · intro q b
    rw [T_mul_dual, map_one]
  · intro q hq b i
    rw [count_T, count_T, ← zpow_add₀ (ne_of_gt (lt_trans zero_lt_one hq))]
    constructor
    · intro h
      have h1 := zpow_right_injective₀ (lt_trans zero_lt_one hq) (ne_of_gt hq) h
      omega
    · rintro rfl
      congr 1
      ring
  · rintro ⟨⟨x, y⟩, h⟩
    have h1 := congrArg Prod.snd h
    simp at h1
    nlinarith [sq_nonneg (2 * y + 1)]
