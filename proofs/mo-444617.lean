import OMAStatements.S_mo_444617
import Mathlib

namespace Helper444617
open OMA.S_mo_444617 Polynomial

theorem cf (n : ℕ) : ((X : ℂ[X]) ^ 2).coeff n = if n = 2 then 1 else 0 := by
  rw [coeff_X_pow]

theorem cg (n : ℕ) : ((X : ℂ[X]) + X ^ 2).coeff n = if n = 1 then 1 else if n = 2 then 1 else 0 := by
  rw [coeff_add, coeff_X, coeff_X_pow]
  by_cases h1 : n = 1 <;> by_cases h2 : n = 2 <;> simp [h1, h2] <;> omega

theorem ch (n : ℕ) : (((X : ℂ[X]) ^ 2).comp (X + X ^ 2)).coeff n =
    if n = 2 then 1 else if n = 3 then 2 else if n = 4 then 1 else 0 := by
  have : ((X : ℂ[X]) ^ 2).comp (X + X ^ 2) = X ^ 2 + C 2 * X ^ 3 + X ^ 4 := by
    simp only [pow_two, mul_comp, X_comp]
    rw [show (C (2:ℂ) : ℂ[X]) = 2 from rfl]; ring
  rw [this, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_X_pow]
  by_cases h2 : n = 2 <;> by_cases h3 : n = 3 <;> by_cases h4 : n = 4 <;> simp [h2, h3, h4] <;> omega

theorem mainAux : ∃ f g : ℂ[X], f.coeff 0 = 0 ∧ g.coeff 0 = 0 ∧
    (∀ p ∈ ({f, g} : Set ℂ[X]), ∀ n, p.coeff n ≠ 0 →
      0 < (p.coeff n).re ∧ (p.coeff n).im = 0) ∧
    Failure Complex.re f g ∧ Failure (fun c => Real.log ‖c‖) f g := by
  refine ⟨X ^ 2, X + X ^ 2, by simp [cf], by simp [cg], ?_, ?_, ?_⟩
  · intro p hp n hn
    rcases hp with rfl | rfl
    · rw [cf] at hn ⊢; split_ifs at hn ⊢ <;> simp_all
    · rw [cg] at hn ⊢; split_ifs at hn ⊢ <;> simp_all
  · refine ⟨1, 3, 2, ?_, ?_, ?_, by norm_num⟩
    · constructor
      · exact ⟨1, by simp [cg], by simp [cg]⟩
      · rintro a ⟨n, hn, rfl⟩
        rw [cg] at hn ⊢; split_ifs at hn ⊢ <;> simp_all <;> norm_num
    · constructor
      · exact ⟨2, by simp [cf], by simp [cf]; norm_num⟩
      · rintro a ⟨n, hn, rfl⟩
        rw [cf] at hn ⊢; split_ifs at hn ⊢ <;> simp_all <;> norm_num
    · constructor
      · exact ⟨3, by rw [ch]; norm_num, by rw [ch]; norm_num⟩
      · rintro a ⟨n, hn, rfl⟩
        rw [ch] at hn ⊢; split_ifs at hn ⊢ <;> simp_all <;> norm_num
  · refine ⟨0, 0, Real.log 2, ?_, ?_, ?_, ?_⟩
    · constructor
      · exact ⟨1, by simp [cg], by simp [cg]⟩
      · rintro a ⟨n, hn, rfl⟩
        rw [cg] at hn ⊢; split_ifs at hn ⊢ <;> simp_all
    · constructor
      · exact ⟨2, by simp [cf], by simp [cf]⟩
      · rintro a ⟨n, hn, rfl⟩
        rw [cf] at hn ⊢; split_ifs at hn ⊢ <;> simp_all
    · constructor
      · refine ⟨3, by rw [ch]; norm_num, ?_⟩
        rw [ch]; norm_num
      · rintro a ⟨n, hn, rfl⟩
        rw [ch] at hn ⊢; split_ifs at hn ⊢ <;> simp_all
        all_goals exact (Real.log_pos (by norm_num)).le
    · exact (Real.log_pos (by norm_num)).ne


end Helper444617

theorem OMA.solution : type_of% @OMA.S_mo_444617.main := Helper444617.mainAux
