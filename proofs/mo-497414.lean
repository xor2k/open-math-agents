import OMAStatements.S_mo_497414
import Mathlib

namespace OMA.S_mo_497414.Aux
lemma realpart (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hQ : a^2+b^2+c^2 ≤ 9) :
    Real.sqrt 3 ≤ 1/a+1/b+1/c ∧ (1/a+1/b+1/c = Real.sqrt 3 → a^2+b^2+c^2 = 9) := by
  set S := 1/a+1/b+1/c with hS
  have hS0 : 0 < S := by positivity
  have h1 : S * (a+b+c) ≥ 9 := by
    rw [hS]; rw [ge_iff_le, ← sub_nonneg]
    have : (1/a+1/b+1/c)*(a+b+c) - 9 = ((a-b)^2*c + (a-c)^2*b + (b-c)^2*a)/(a*b*c) := by
      field_simp; ring
    rw [this]; positivity
  have h2 : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]
  have h3 : S^2 * (3*(a^2+b^2+c^2)) ≥ 81 := by
    have hT : 0 < a+b+c := by positivity
    have : (S*(a+b+c))^2 ≥ 81 := by nlinarith
    calc S^2 * (3*(a^2+b^2+c^2)) ≥ S^2 * (a+b+c)^2 := by gcongr
      _ = (S*(a+b+c))^2 := by ring
      _ ≥ 81 := this
  have h4 : S^2 ≥ 3 := by nlinarith [sq_nonneg S]
  refine ⟨?_, fun h => ?_⟩
  · apply Real.sqrt_le_iff.2 ⟨hS0.le, by linarith⟩
  · have : S^2 = 3 := by rw [h]; exact Real.sq_sqrt (by norm_num)
    rw [this] at h3
    nlinarith

theorem mainAux :
    ∀ (n : ℕ) (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin (n + 1))),
      ‖p₁‖ = 1 → ‖p₂‖ = 1 → ‖p₃‖ = 1 → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
        Real.sqrt 3 ≤ 1 / ‖p₁ - p₂‖ + 1 / ‖p₁ - p₃‖ + 1 / ‖p₂ - p₃‖ ∧
        (1 / ‖p₁ - p₂‖ + 1 / ‖p₁ - p₃‖ + 1 / ‖p₂ - p₃‖ = Real.sqrt 3 ↔ p₁ + p₂ + p₃ = 0) := by
  intro n p₁ p₂ p₃ h1 h2 h3 h12 h13 h23
  have key : ‖p₁ - p₂‖^2 + ‖p₁ - p₃‖^2 + ‖p₂ - p₃‖^2 + ‖p₁ + p₂ + p₃‖^2 = 9 := by
    have e1 : inner ℝ p₁ p₁ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
    have e2 : inner ℝ p₂ p₂ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
    have e3 : inner ℝ p₃ p₃ = 1 := by rw [real_inner_self_eq_norm_sq, h3]; norm_num
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [real_inner_comm p₁ p₂, real_inner_comm p₁ p₃, real_inner_comm p₂ p₃]
    linarith
  have ha : 0 < ‖p₁ - p₂‖ := norm_pos_iff.2 (sub_ne_zero.2 h12)
  have hb : 0 < ‖p₁ - p₃‖ := norm_pos_iff.2 (sub_ne_zero.2 h13)
  have hc : 0 < ‖p₂ - p₃‖ := norm_pos_iff.2 (sub_ne_zero.2 h23)
  have hs := sq_nonneg ‖p₁ + p₂ + p₃‖
  obtain ⟨r1, r2⟩ := realpart _ _ _ ha hb hc (by linarith)
  refine ⟨r1, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := r2 h
    have : ‖p₁ + p₂ + p₃‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 (by simpa using this)
  · have hz : ‖p₁ + p₂ + p₃‖ = 0 := by rw [h]; simp
    have hq : inner ℝ p₁ p₂ = -1/2 := by
      have hp3 : p₃ = -(p₁ + p₂) := eq_neg_of_add_eq_zero_right h
      have : ‖p₁ + p₂‖ ^ 2 = 1 := by rw [hp3, norm_neg] at h3; rw [h3]; norm_num
      have e1 : inner ℝ p₁ p₁ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
      have e2 : inner ℝ p₂ p₂ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
      rw [← real_inner_self_eq_norm_sq] at this
      simp only [inner_add_left, inner_add_right] at this
      rw [real_inner_comm p₁ p₂] at this
      linarith
    have hq3 : inner ℝ p₂ p₃ = -1/2 := by
      have hp1 : p₁ = -(p₂ + p₃) := eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
      have : ‖p₂ + p₃‖ ^ 2 = 1 := by rw [hp1, norm_neg] at h1; rw [h1]; norm_num
      have e2 : inner ℝ p₂ p₂ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
      have e3 : inner ℝ p₃ p₃ = 1 := by rw [real_inner_self_eq_norm_sq, h3]; norm_num
      rw [← real_inner_self_eq_norm_sq] at this
      simp only [inner_add_left, inner_add_right] at this
      rw [real_inner_comm p₂ p₃] at this
      linarith
    have hq2 : inner ℝ p₁ p₃ = -1/2 := by
      have hp2 : p₂ = -(p₁ + p₃) := eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
      have : ‖p₁ + p₃‖ ^ 2 = 1 := by rw [hp2, norm_neg] at h2; rw [h2]; norm_num
      have e1 : inner ℝ p₁ p₁ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
      have e3 : inner ℝ p₃ p₃ = 1 := by rw [real_inner_self_eq_norm_sq, h3]; norm_num
      rw [← real_inner_self_eq_norm_sq] at this
      simp only [inner_add_left, inner_add_right] at this
      rw [real_inner_comm p₁ p₃] at this
      linarith
    have sq3 : ∀ x y : EuclideanSpace ℝ (Fin (n + 1)), ‖x‖ = 1 → ‖y‖ = 1 → inner ℝ x y = -1/2 →
        ‖x - y‖ = Real.sqrt 3 := by
      intro x y hx hy hxy
      have : ‖x - y‖ ^ 2 = 3 := by
        rw [norm_sub_sq_real, hx, hy, hxy]; norm_num
      rw [← this, Real.sqrt_sq (norm_nonneg _)]
    rw [sq3 p₁ p₂ h1 h2 hq, sq3 p₁ p₃ h1 h3 hq2, sq3 p₂ p₃ h2 h3 hq3]
    have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 3 := by positivity
    field_simp
    linarith
end OMA.S_mo_497414.Aux
theorem OMA.solution : type_of% @OMA.S_mo_497414.main := OMA.S_mo_497414.Aux.mainAux
