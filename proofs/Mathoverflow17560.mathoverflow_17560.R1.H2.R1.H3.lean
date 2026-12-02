import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1
import Mathlib

/-! The four exponentials are the real powers of the positive bases 2 and 3,
with exponents 1 and x. -/

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1.H3 := by
  rintro x ⟨m, hm⟩ ⟨n, hn⟩ i j
  have algebraicExp (b k : ℕ) (y : ℝ) (hb : 0 < (b : ℝ))
      (hk : (b : ℝ) ^ y = k) :
      ¬ Transcendental ℚ (Complex.exp ((y : ℂ) * (Real.log b : ℂ))) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm y,
      ← Real.rpow_def_of_pos hb, hk, Complex.ofReal_natCast]
    exact fun h => h (isAlgebraic_natCast (R := ℚ) k)
  fin_cases i <;> fin_cases j
  · change ¬ Transcendental ℚ (Complex.exp (1 * (Real.log 2 : ℂ)))
    rw [← Complex.ofReal_one]
    exact algebraicExp 2 2 1 (by norm_num) (Real.rpow_one _)
  · change ¬ Transcendental ℚ (Complex.exp (1 * (Real.log 3 : ℂ)))
    rw [← Complex.ofReal_one]
    exact algebraicExp 3 3 1 (by norm_num) (Real.rpow_one _)
  · exact algebraicExp 2 m x (by norm_num) hm
  · exact algebraicExp 3 n x (by norm_num) hn
