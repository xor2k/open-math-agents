import OMAStatements.S_mo_479591
import Mathlib

namespace OMA.S_mo_479591.Sol

noncomputable def circ (c : ℝ) (s : ℝ) : ℝ × ℝ := (Real.cos (c * s), Real.sin (c * s))

lemma circ_smooth (c : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (circ c) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => c * s) :=
    contDiff_const.mul contDiff_id
  exact (Real.contDiff_cos.comp h).prodMk (Real.contDiff_sin.comp h)

lemma circ_deriv (c s : ℝ) : deriv (circ c) s = (-(c * Real.sin (c * s)), c * Real.cos (c * s)) := by
  have h1 : HasDerivAt (fun s : ℝ => c * s) c s := by simpa using (hasDerivAt_id s).const_mul c
  have h2 := (Real.hasDerivAt_cos (c * s)).comp s h1
  have h3 := (Real.hasDerivAt_sin (c * s)).comp s h1
  have := h2.prodMk h3
  refine (HasDerivAt.deriv this).trans ?_
  simp [mul_comm]

lemma circ_integral (c : ℝ) :
    ∫ s in (0:ℝ)..1, ((-(circ c s).2) * (deriv (circ c) s).1 + (circ c s).1 * (deriv (circ c) s).2) = c := by
  have key : ∀ s, ((-(circ c s).2) * (deriv (circ c) s).1 + (circ c s).1 * (deriv (circ c) s).2) = c := by
    intro s
    rw [circ_deriv]
    simp only [circ]
    have := Real.sin_sq_add_cos_sq (c * s)
    calc _ = c * (Real.sin (c * s) ^ 2 + Real.cos (c * s) ^ 2) := by ring
      _ = c := by rw [this, mul_one]
  rw [intervalIntegral.integral_congr (g := fun _ => c) (fun s _ => key s)]
  simp

end OMA.S_mo_479591.Sol

open OMA.S_mo_479591.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_479591.main := by
  refine ⟨circ (2 * Real.pi), circ (4 * Real.pi), circ_smooth _, circ_smooth _, ?_, ?_, ?_, fun p => -p.2,
    fun p => p.1, ?_, ?_, ?_⟩
  · intro s
    simp only [circ]
    rw [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro s
    simp only [circ]
    have e : 4 * Real.pi * (s + 1) = 4 * Real.pi * s + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  · apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      simp only [circ]
      rw [show 4 * Real.pi * (t / 2) = 2 * Real.pi * t by ring]
    · rintro _ ⟨t, ht, rfl⟩
      by_cases h : t ≤ 1 / 2
      · refine ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
        simp only [circ]
        rw [show 2 * Real.pi * (2 * t) = 4 * Real.pi * t by ring]
      · refine ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        simp only [circ]
        have e : 4 * Real.pi * t = 2 * Real.pi * (2 * t - 1) + 2 * Real.pi := by ring
        rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · exact contDiff_snd.neg
  · exact contDiff_fst
  · have h1 := circ_integral (2 * Real.pi)
    have h2 := circ_integral (4 * Real.pi)
    simp only [] at h1 h2 ⊢
    rw [h1, h2, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    intro h
    nlinarith [Real.pi_pos]
