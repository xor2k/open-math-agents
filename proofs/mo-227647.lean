import OMAStatements.S_mo_227647
import Mathlib.NumberTheory.ZetaValues

namespace SobolevBounds

private lemma basel :
    HasSum (fun k : ℤ => 1 / (k : ℝ) ^ 2) (Real.pi ^ 2 / 3) := by
  rw [show Real.pi ^ 2 / 3 = Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6 by ring]
  apply HasSum.of_nat_of_neg_add_one
  · simpa using hasSum_zeta_two
  · have h := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h
    simpa [← neg_add_rev] using h

private lemma bound (c : ℤ → ℂ) (hc : c 0 = 0) (a b : ℝ) (k : ℤ) :
    2 * a * b * ‖c k‖ ≤
      a ^ 2 * (1 / (k : ℝ) ^ 2) + b ^ 2 * ((k : ℝ) ^ 2 * ‖c k‖ ^ 2) := by
  by_cases hk : k = 0
  · simp [hk, hc]
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  field_simp
  rw [le_div_iff₀ (sq_pos_of_ne_zero h)]
  nlinarith only [sq_nonneg (a - b * (k : ℝ) ^ 2 * ‖c k‖)]

end SobolevBounds

open SobolevBounds

theorem OMA.solution : type_of% @OMA.S_mo_227647.main := by
  constructor
  · intro s hs
    constructor
    · intro c hc h
      have le (k : ℤ) : ‖c k‖ ^ 2 ≤ |(k : ℝ)| ^ (2 * s) * ‖c k‖ ^ 2 := by
        by_cases hk : k = 0
        · simp [hk, hc]
        have hab : 1 ≤ |(k : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hk
        exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hab (by positivity))
      have ht := Summable.of_nonneg_of_le (fun k => sq_nonneg ‖c k‖) le h
      exact ⟨ht, ht.tsum_le_tsum le h⟩
    · refine ⟨fun k => if k = 1 then 1 else 0, by simp, ?_, ?_⟩
      · simp [apply_ite]
      · apply tsum_congr
        intro k
        by_cases hk : k = 1 <;> simp [hk]
  constructor
  · intro c hc h
    have le (k : ℤ) : ‖c k‖ ≤ 1 / (k : ℝ) ^ 2 + (k : ℝ) ^ 2 * ‖c k‖ ^ 2 := by
      linarith [bound c hc 1 1 k, norm_nonneg (c k)]
    have ht := Summable.of_nonneg_of_le (fun k => norm_nonneg (c k)) le
      (basel.summable.add h)
    refine ⟨ht, ?_⟩
    let a := ∑' k : ℤ, ‖c k‖
    let b := Real.pi ^ 2 / 3
    have hb : 0 < b := by unfold b; positivity
    have hi := (ht.mul_left (2 * a * b)).tsum_le_tsum (bound c hc a b)
      ((basel.summable.mul_left (a ^ 2)).add (h.mul_left (b ^ 2)))
    rw [Summable.tsum_add (basel.summable.mul_left _) (h.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, basel.tsum_eq] at hi
    apply le_of_mul_le_mul_left _ hb
    unfold a b at *
    linarith
  · let c : ℤ → ℂ := fun k => ↑(1 / (k : ℝ) ^ 2 : ℝ)
    have hn (k : ℤ) : ‖c k‖ = 1 / (k : ℝ) ^ 2 := by
      unfold c
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have he (k : ℤ) : (k : ℝ) ^ 2 * ‖c k‖ ^ 2 = 1 / (k : ℝ) ^ 2 := by
      rw [hn]
      by_cases hk : (k : ℝ) = 0
      · simp [hk]
      field_simp
    refine ⟨c, by simp [c], ?_, ?_, ?_⟩
    · simp_rw [he]
      exact basel.summable
    · simp_rw [hn, basel.tsum_eq]
      positivity
    · simp_rw [he, hn, basel.tsum_eq, sq]
