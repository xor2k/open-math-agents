import OMAStatements.S_mo_22999
import Mathlib

open OMA.S_mo_22999 in
theorem OMA.solution : type_of% @OMA.S_mo_22999.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m W zeroW pull e ω h
    refine ⟨h ω, ?_⟩
    rintro ⟨i, hi⟩ c hc rfl
    apply hi
    rw [hc i]; ring
  · intro c w hw
    refine ⟨⟨fun h hc => h (by rw [hc]; ring), fun h => mul_ne_zero h hw⟩, by ring⟩
  · intro p hp
    obtain ⟨x1, y1, x2, y2⟩ := p
    simp only [onS3, dot4] at hp
    have hA : hopfAlpha ⟨x1, y1, x2, y2⟩ (hopfReeb ⟨x1, y1, x2, y2⟩) = 1 := by
      simp only [hopfAlpha, hopfReeb]; linear_combination hp
    have hD : hopfDAlpha (hopfHoriz1 ⟨x1, y1, x2, y2⟩) (hopfHoriz2 ⟨x1, y1, x2, y2⟩) = 2 := by
      simp only [hopfDAlpha, hopfHoriz1, hopfHoriz2]; linear_combination 2 * hp
    refine ⟨?_, ?_, ?_, hA, ?_, ?_, ?_, hD, ?_⟩
    · simp only [isTangentS3, dot4, hopfReeb]; ring
    · simp only [isTangentS3, dot4, hopfHoriz1]; ring
    · simp only [isTangentS3, dot4, hopfHoriz2]; ring
    · simp only [hopfAlpha, hopfHoriz1]; ring
    · simp only [hopfAlpha, hopfHoriz2]; ring
    · rintro ⟨a, b, c, d⟩ hv
      simp only [isTangentS3, dot4] at hv
      simp only [hopfDAlpha, hopfReeb]
      linear_combination (-2) * hv
    · intro c
      rw [hA, hD]
      refine ⟨by ring, ?_⟩
      constructor
      · intro h hc; apply h; rw [hc]; ring
      · intro hc
        have : (c * 1) * (c * 2) = 2 * (c * c) := by ring
        rw [this]
        exact mul_ne_zero two_ne_zero (mul_ne_zero hc hc)
