import OMAStatements.S_mo_486745
import Mathlib.Analysis.ODE.Gronwall
open OMA.S_mo_486745
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_486745.main := by
  intro Q ρ π γ hγ _ hQ hπ hρ t ht
  let v (x : ℝ) : Lp ℝ 1 (volume : Measure ℝ) :=
    Real.exp x • (F (ρ x) - F π)
  let v' (x : ℝ) : Lp ℝ 1 (volume : Measure ℝ) :=
    Real.exp x • (F (Q (ρ x)) - F π)
  have hv (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt v (v' x) (Ici 0) x := by
    have h := (Real.hasDerivAt_exp x).hasDerivWithinAt.smul ((hρ x hx).sub_const (F π))
    have heq : Real.exp x • (F (Q (ρ x)) - F (ρ x)) +
        Real.exp x • (F (ρ x) - F π) = v' x := by
      rw [← smul_add, sub_add_sub_cancel]
    rw [heq] at h
    exact h
  have hc : ContinuousOn v (Icc 0 t) := by
    intro x hx
    exact (hv x hx.1).continuousWithinAt.mono (fun _ hy => hy.1)
  have hb (x : ℝ) (hx : x ∈ Ico 0 t) : ‖v' x‖ ≤ γ * ‖v x‖ + 0 := by
    have h := hQ (ρ x) π
    rw [hπ] at h
    change ‖F (Q (ρ x)) - F π‖ ≤ γ * ‖F (ρ x) - F π‖ at h
    simpa [v, v', norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x),
      mul_left_comm] using mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hc
    (fun x hx => (hv x hx.1).mono (fun y hy => hx.1.trans hy))
    (le_refl ‖v 0‖) hb t ⟨ht, le_rfl⟩
  have he : Real.exp t * W₁ (ρ t) π ≤ W₁ (ρ 0) π * Real.exp (γ * t) := by
    simpa [gronwallBound, ne_of_gt hγ, v, W₁, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos t)] using hg
  calc
    W₁ (ρ t) π ≤ (W₁ (ρ 0) π * Real.exp (γ * t)) / Real.exp t :=
      (le_div_iff₀ (Real.exp_pos t)).2 (by simpa [mul_comm] using he)
    _ = W₁ (ρ 0) π * Real.exp ((γ - 1) * t) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
