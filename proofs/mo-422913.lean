import OMAStatements.S_mo_422913
import Mathlib

namespace OMA.S_mo_422913

lemma key (a b c d e f : ℝ) (h1 : b * f = e * c) (h2 : a * f = d * c) (h3 : a * e = d * b)
    (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : ∃ t : ℝ, d = t * a ∧ e = t * b ∧ f = t * c := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := fun hc => hne ⟨ha, hb, hc⟩
      refine ⟨f / c, ?_, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, eq_div_iff hc]; linarith
      · rw [div_mul_eq_mul_div, eq_div_iff hc]; linarith
      · rw [div_mul_cancel₀ _ hc]
    · refine ⟨e / b, ?_, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, eq_div_iff hb]; linarith
      · rw [div_mul_cancel₀ _ hb]
      · rw [div_mul_eq_mul_div, eq_div_iff hb]; linarith
  · refine ⟨d / a, ?_, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ ha]
    · rw [div_mul_eq_mul_div, eq_div_iff ha]; linarith
    · rw [div_mul_eq_mul_div, eq_div_iff ha]; linarith

theorem sol : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, X.transpose = -X → X ≠ 0 →
      ∀ Y : Matrix (Fin 3) (Fin 3) ℝ, Y.transpose = -Y →
        (X * Y = Y * X ↔ ∃ c : ℝ, Y = c • X) := by
  intro X hX hX0 Y hY
  constructor
  · intro h
    have sk : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), M.transpose = -M → ∀ i j, M i j = - M j i := by
      intro M hM i j
      have := congrFun (congrFun hM i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
      linarith [this]
    have x00 := sk X hX 0 0
    have x11 := sk X hX 1 1
    have x22 := sk X hX 2 2
    have x10 := sk X hX 1 0
    have x20 := sk X hX 2 0
    have x21 := sk X hX 2 1
    have y00 := sk Y hY 0 0
    have y11 := sk Y hY 1 1
    have y22 := sk Y hY 2 2
    have y10 := sk Y hY 1 0
    have y20 := sk Y hY 2 0
    have y21 := sk Y hY 2 1
    have c01 := congrFun (congrFun h 0) 1
    have c02 := congrFun (congrFun h 0) 2
    have c12 := congrFun (congrFun h 1) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at c01 c02 c12
    have x00' : X 0 0 = 0 := by linarith
    have x11' : X 1 1 = 0 := by linarith
    have x22' : X 2 2 = 0 := by linarith
    have y00' : Y 0 0 = 0 := by linarith
    have y11' : Y 1 1 = 0 := by linarith
    have y22' : Y 2 2 = 0 := by linarith
    simp only [x00', x11', x22', y00', y11', y22', x10, x20, x21, y10, y20, y21] at c01 c02 c12
    obtain ⟨t, ht1, ht2, ht3⟩ := key (X 0 1) (X 0 2) (X 1 2) (Y 0 1) (Y 0 2) (Y 1 2)
      (by linarith) (by linarith) (by linarith) (by
        rintro ⟨h1, h2, h3⟩
        clear sk h c01 c02 c12
        apply hX0
        ext i j
        fin_cases i <;> fin_cases j <;> simp_all)
    refine ⟨t, ?_⟩
    clear sk h c01 c02 c12
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨c, rfl⟩
    simp [Matrix.mul_smul, Matrix.smul_mul]

end OMA.S_mo_422913

theorem OMA.solution : type_of% @OMA.S_mo_422913.main := OMA.S_mo_422913.sol
