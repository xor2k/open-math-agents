import OMAStatements.S_mo_267960
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267960.main := by
  intro p a hp ha
  dsimp only
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have hsp1 : 1 < Real.sqrt p := by
    have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
    rw [h1]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hlo : -2 * Real.sqrt p ≤ a := by linarith [(abs_le.mp ha).1]
  have hhi : a ≤ 2 * Real.sqrt p := (abs_le.mp ha).2
  have hNlo : (Real.sqrt p - 1) ^ 2 ≤ p + 1 - a := by nlinarith [hsq, hhi]
  have hNhi : p + 1 - a ≤ (Real.sqrt p + 1) ^ 2 := by nlinarith [hsq, hlo]
  have hNpos : 0 < p + 1 - a := by nlinarith [hsp1, hNlo]
  have hNne : p + 1 - a ≠ 0 := ne_of_gt hNpos
  have hid : ∀ x : ℝ, p + 1 - x ≠ 0 → (2 - x) / (p + 1 - x) = 1 - (p - 1) / (p + 1 - x) :=
    fun x hx ↦ by field_simp; ring
  have hmono : ∀ a₁ a₂ : ℝ, a₁ ≤ a₂ → a₂ ≤ 2 * Real.sqrt p →
      (2 - a₂) / (p + 1 - a₂) ≤ (2 - a₁) / (p + 1 - a₁) := fun a₁ a₂ h12 h2 ↦ by
    have hp2 : 0 < p + 1 - a₂ := by nlinarith [hsq, hsp1, h2]
    have hp1 : 0 < p + 1 - a₁ := by linarith
    rw [hid a₂ (ne_of_gt hp2), hid a₁ (ne_of_gt hp1)]
    have hdiv : (p - 1) / (p + 1 - a₁) ≤ (p - 1) / (p + 1 - a₂) :=
      div_le_div_of_nonneg_left (by linarith) hp2 (by linarith)
    linarith
  have hlow_eq : (2 - 2 * Real.sqrt p) / (p + 1 - 2 * Real.sqrt p) = -2 / (Real.sqrt p - 1) := by
    have hden : p + 1 - 2 * Real.sqrt p = (Real.sqrt p - 1) ^ 2 := by nlinarith [hsq]
    have hne : Real.sqrt p - 1 ≠ 0 := by linarith
    rw [hden]; field_simp; ring
  have hhi_eq : (2 - (-2 * Real.sqrt p)) / (p + 1 - (-2 * Real.sqrt p)) = 2 / (Real.sqrt p + 1) := by
    have hden : p + 1 - (-2 * Real.sqrt p) = (Real.sqrt p + 1) ^ 2 := by nlinarith [hsq]
    have hne : Real.sqrt p + 1 ≠ 0 := by linarith
    rw [hden]; field_simp; ring
  refine ⟨⟨hNlo, hNhi, hNpos⟩, hid a hNne, hmono, ?_, ?_⟩
  · rw [← hlow_eq]; exact hmono a (2 * Real.sqrt p) hhi le_rfl
  · rw [← hhi_eq]; exact hmono (-2 * Real.sqrt p) a hlo (by linarith)
