import OMAStatements.S_mo_463240
import Mathlib

open OMA.S_mo_463240

lemma OMA.part1 (z w : ℂ) (hz : z ≠ 0) : IndependentOfLog z w ↔ ∃ n : ℤ, w = (n : ℂ) := by
  constructor
  · intro h
    have h1 := h (Complex.log z) (Complex.log z + 2 * Real.pi * Complex.I)
      (Complex.exp_log hz) (by rw [Complex.exp_add]; simp [Complex.exp_log hz])
    have h2 : Complex.exp (w * (2 * Real.pi * Complex.I)) = 1 := by
      have : w * (Complex.log z + 2 * Real.pi * Complex.I) =
          w * Complex.log z + w * (2 * Real.pi * Complex.I) := by ring
      rw [this, Complex.exp_add] at h1
      have hne : Complex.exp (w * Complex.log z) ≠ 0 := Complex.exp_ne_zero _
      have := h1.symm
      rw [← mul_one (Complex.exp (w * Complex.log z))] at this
      exact mul_left_cancel₀ hne (by simpa using h1.symm)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h2
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_right_cancel₀ hpi
    rw [hn]
  · rintro ⟨n, rfl⟩ a b ha hb
    rw [Complex.exp_int_mul, Complex.exp_int_mul, ha, hb]

theorem OMA.solution : type_of% @OMA.S_mo_463240.main := by
  refine ⟨OMA.part1, fun z hz h => ?_⟩
  obtain ⟨n, hn⟩ := (OMA.part1 z _ hz).mp h
  have := congrArg Complex.im hn
  simp at this
