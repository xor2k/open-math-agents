import OMAStatements.S_arxiv_2312_05064
import Mathlib

namespace OMA_Helpers

lemma key (A a b : ℝ) (hA : 1 ≤ A) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    a * A - a * Real.log a < b * A - b * Real.log b := by
  have hb0 : 0 < b := lt_of_le_of_lt ha hab
  have hlb : Real.log b ≤ 0 := Real.log_nonpos hb0.le hb
  rcases ha.eq_or_lt with h | h
  · subst h
    nlinarith [mul_pos hb0 (by linarith : 0 < A - Real.log b)]
  · have h1 : Real.log (b / a) < b / a - 1 :=
      Real.log_lt_sub_one_of_pos (by positivity) (by
        intro h2
        rw [div_eq_one_iff_eq h.ne'] at h2
        linarith)
    rw [Real.log_div hb0.ne' h.ne'] at h1
    have h2 := mul_lt_mul_of_pos_left h1 h
    have h3 : a * (b / a - 1) = b - a := by field_simp
    rw [h3] at h2
    nlinarith [mul_nonneg (sub_pos.2 hab).le (by linarith : 0 ≤ A - 1 - Real.log b)]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_05064.main := by
  intro n A hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    by_contra hA
    push Not at hA
    have ht : Real.exp ((A - 1) / n) < 1 := by
      have h0 := Real.exp_lt_exp.2 (div_neg_of_neg_of_pos (by linarith : A - 1 < 0) hn')
      rwa [Real.exp_zero] at h0
    have h1 := h ⟨(Real.exp_pos _).le, ht.le⟩ ⟨zero_le_one, le_refl _⟩ ht
    have h2 : Real.exp ((A - 1) / n) ^ n = Real.exp (A - 1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    simp only [OMA.S_arxiv_2312_05064.heightProfile, h2, Real.log_exp, one_pow,
      Real.log_one] at h1
    nlinarith [Real.add_one_le_exp (A - 1)]
  · intro hA a ha b hb hab
    exact OMA_Helpers.key A (a ^ n) (b ^ n) hA (pow_nonneg ha.1 n)
      (pow_lt_pow_left₀ hab ha.1 hn.ne') (pow_le_one₀ hb.1 hb.2)
