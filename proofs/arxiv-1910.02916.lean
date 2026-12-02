import OMAStatements.S_arxiv_1910_02916
import Mathlib

namespace OMA.P1910

lemma key (a b c v δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hv : v = 3*a+3*b^2+c^3)
  (h1 : v^2 < δ) (h2 : 2*v + v^2/3 < δ) : 6*a+3*a^2+4*b^3+3*b^4+c^6 < δ := by
  subst hv
  rcases le_total b 1 with hb1 | hb1 <;>
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc, pow_nonneg hc 3, mul_nonneg (pow_nonneg hc 3) ha, mul_nonneg (pow_nonneg hc 3) (sq_nonneg b), mul_nonneg ha (sq_nonneg b), mul_nonneg (sq_nonneg b) (sub_nonneg.2 hb1), mul_nonneg (pow_nonneg hb 3) (sub_nonneg.2 hb1)]

end OMA.P1910

open OMA.S_arxiv_1910_02916 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02916.main := by
  intro δ hδ
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 9 + 3*δ by linarith)
  have hs3 : 3 ≤ Real.sqrt (9 + 3*δ) := by
    nlinarith [Real.sqrt_nonneg (9 + 3*δ)]
  have hr6 : (δ ^ ((1:ℝ)/6)) ^ 6 = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have hr3 : (δ ^ ((1:ℝ)/6)) ^ 3 = Real.sqrt δ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have hr0 : 0 ≤ δ ^ ((1:ℝ)/6) := Real.rpow_nonneg hδ.le _
  have A : δ ≤ gain ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 ∧
      vol ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 = Real.sqrt (9 + 3 * δ) - 3 := by
    unfold gain vol; constructor <;> nlinarith
  have B : δ ≤ gain 0 0 (δ ^ ((1:ℝ) / 6)) ∧ vol 0 0 (δ ^ ((1:ℝ) / 6)) = Real.sqrt δ := by
    unfold gain vol; constructor
    · rw [hr6]; linarith
    · rw [hr3]; ring
  refine ⟨?_, A, B⟩
  apply IsLeast.csInf_eq
  constructor
  · rcases min_choice (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) with h | h <;> rw [h]
    · exact ⟨_, 0, 0, by linarith, le_rfl, le_rfl, A.1, A.2.symm⟩
    · exact ⟨0, 0, _, le_rfl, le_rfl, hr0, B.1, B.2.symm⟩
  · rintro v ⟨a, b, c, ha, hb, hc, hg, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    have hv0 : 0 ≤ vol a b c := by unfold vol; positivity
    have l1 := lt_of_lt_of_le hlt (min_le_right _ _)
    have l2 := lt_of_lt_of_le hlt (min_le_left _ _)
    have q1 : (vol a b c)^2 < δ := by
      have := Real.sqrt_nonneg δ
      have hd := Real.sq_sqrt hδ.le
      nlinarith
    have q2 : 2 * vol a b c + (vol a b c)^2/3 < δ := by nlinarith
    have := OMA.P1910.key a b c (vol a b c) δ ha hb hc rfl q1 q2
    unfold gain at hg; linarith
