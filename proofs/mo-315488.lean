import OMAStatements.S_mo_315488
import Mathlib

open OMA.S_mo_315488

theorem OMA.solution : type_of% @OMA.S_mo_315488.main := by
  intro A _ hchar
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Truncated Whitney-sum abelian group laws
    intro x y z
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Prod.ext <;> (simp only [swMul]; ring)
    · apply Prod.ext <;> (simp only [swMul]; ring)
    · apply Prod.ext <;> simp [swMul]
    · apply Prod.ext
      · simp only [swMul]; exact hchar x.1
      · simp only [swMul]
        have : x.2 + x.1 * x.1 + (x.2 + x.1 ^ 2) = (x.2 + x.2) + (x.1 ^ 2 + x.1 ^ 2) := by ring
        rw [this, hchar, hchar, add_zero]
  · -- (2) Kirby-Taylor Pin^- obstruction
    intro x
    have heq : swMul x (swDet x) = (0, x.2 + x.1 ^ 2) := by
      apply Prod.ext
      · simp only [swMul, swDet]; exact hchar x.1
      · simp only [swMul, swDet]; ring
    exact ⟨heq, by rw [heq, Prod.mk.injEq]; simp⟩
  · -- (3) Pin^+ obstruction
    intro x
    have h3 : swMul (swDet x) (swMul (swDet x) (swDet x)) = (x.1, x.1 ^ 2) := by
      apply Prod.ext
      · simp only [swMul, swDet]
        calc x.1 + (x.1 + x.1) = x.1 + 0 := by rw [hchar]
          _ = x.1 := add_zero _
      · simp only [swMul, swDet]
        have : 0 + x.1 * (x.1 + x.1) + (0 + x.1 * x.1 + 0) =
            (x.1 ^ 2 + x.1 ^ 2) + x.1 ^ 2 := by ring
        rw [this, hchar, zero_add]
    have heq : swMul x (swMul (swDet x) (swMul (swDet x) (swDet x))) = (0, x.2) := by
      rw [h3]
      apply Prod.ext
      · simp only [swMul]; exact hchar x.1
      · simp only [swMul]
        have : x.2 + x.1 * x.1 + x.1 ^ 2 = x.2 + (x.1 ^ 2 + x.1 ^ 2) := by ring
        rw [this, hchar, add_zero]
    exact ⟨heq, by rw [heq, Prod.mk.injEq]; simp⟩
  · -- (4) Codimension-1 Poincare dual induction from Spin M
    intro x wL h
    simp only [swMul, Prod.mk.injEq] at h
    obtain ⟨h1, h2'⟩ := h
    have hwL : wL = x.1 := by
      have := congrArg (· + x.1) h1
      rw [zero_add, add_assoc, add_comm wL x.1, ← add_assoc, hchar, zero_add] at this
      exact this
    have hpin : x.2 + x.1 ^ 2 = 0 := by
      rw [hwL] at h2'
      simpa [sq] using h2'
    exact ⟨hwL, hpin, fun hx1 => by simpa [hx1] using hpin⟩
  · -- (5) Spin^c / Spin^h twist
    intro x c hx1
    have heq : swMul x (0, c) = (0, x.2 + c) := by
      apply Prod.ext <;> simp [swMul, hx1]
    exact ⟨heq, fun hx2 hc => by rw [heq, hx2, hc, add_zero]⟩
