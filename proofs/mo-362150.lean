import OMAStatements.S_mo_362150

open OMA.S_mo_362150
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_362150.main := by
  have h₁ : {x : ℝ | |x| ≤ 1} = Set.Icc (-1 : ℝ) 1 := by
    ext x
    change |x| ≤ 1 ↔ -1 ≤ x ∧ x ≤ 1
    exact abs_le
  have h₂ : {x : ℝ | |2 * x| ≤ 1} = Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
    ext x
    change |2 * x| ≤ 1 ↔ -(1 / 2) ≤ x ∧ x ≤ 1 / 2
    rw [abs_le]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hu⟩
      exact ⟨by linarith, by linarith⟩
  rw [h₁, h₂, Real.volume_Icc, Real.volume_Icc]
  norm_num
