import OMAStatements.S_mo_197878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := by
  intro L r hr hL
  refine ⟨fun x hx => ?_, fun y hy hs => ?_⟩
  · obtain ⟨h0, h1⟩ := hx
    have key : ∀ y : ℝ, r ≤ y → y ≤ L - r → |x - y| ≤ r →
        y ∈ Set.Icc (0:ℝ) L ∧ Metric.closedBall y r ⊆ Set.Icc (0:ℝ) L ∧ dist x y ≤ r := by
      intro y a b c
      refine ⟨⟨by linarith, by linarith⟩, fun z hz => ?_, by simpa [Real.dist_eq] using c⟩
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    by_cases a : x < r
    · obtain ⟨p, q, s⟩ := key r le_rfl (by linarith) (by rw [abs_le]; constructor <;> linarith)
      exact ⟨r, p, q, s⟩
    by_cases b : L - r < x
    · obtain ⟨p, q, s⟩ := key (L - r) (by linarith) le_rfl (by rw [abs_le]; constructor <;> linarith)
      exact ⟨L - r, p, q, s⟩
    · obtain ⟨p, q, s⟩ := key x (by linarith) (by linarith) (by simpa using hr)
      exact ⟨x, p, q, s⟩
  · have : y - r ∈ Set.Icc (0:ℝ) L := hs (by simp [Real.dist_eq, abs_of_nonneg hr])
    rw [Real.dist_eq]
    have := this.1
    rw [abs_of_nonpos (by linarith [hy.1])]; linarith
