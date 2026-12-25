import OMAStatements.S_mo_314373
import Mathlib

open OMA.S_mo_314373

theorem OMA.solution : type_of% @OMA.S_mo_314373.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 2D sigma-model Bogomolny BPS bound and (anti-)holomorphic equality
    intro E _ _ J hiso hJ2 ux uy
    have hnormJ : ∀ u : E, ‖J u‖ = ‖u‖ := fun u => by
      have hsq : ‖J u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hiso]
      nlinarith [norm_nonneg (J u), norm_nonneg u]
    have hskew : inner ℝ ux (J uy) = -inner ℝ (J ux) uy := by
      have := hiso ux (J uy)
      rw [hJ2 uy, inner_neg_right] at this
      linarith
    have hsub : ‖uy + J ux‖ ^ 2 = ‖ux‖ ^ 2 + ‖uy‖ ^ 2 - 2 * inner ℝ ux (J uy) := by
      rw [norm_add_sq_real, hnormJ ux]
      have : inner ℝ uy (J ux) = inner ℝ (J ux) uy := real_inner_comm (J ux) uy
      linarith
    have hadd : ‖uy - J ux‖ ^ 2 = ‖ux‖ ^ 2 + ‖uy‖ ^ 2 + 2 * inner ℝ ux (J uy) := by
      rw [norm_sub_sq_real, hnormJ ux]
      have : inner ℝ uy (J ux) = inner ℝ (J ux) uy := real_inner_comm (J ux) uy
      linarith
    refine ⟨abs_le.mpr ⟨by linarith [sq_nonneg ‖uy - J ux‖], by linarith [sq_nonneg ‖uy + J ux‖]⟩,
      ?_, ?_⟩
    · constructor
      · intro heq
        have h0 : ‖uy + J ux‖ ^ 2 = 0 := by linarith
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      · intro heq; rw [heq, map_neg, hJ2 ux, neg_neg, real_inner_self_eq_norm_sq, norm_neg, hnormJ ux]; ring
    · constructor
      · intro heq
        have h0 : ‖uy - J ux‖ ^ 2 = 0 := by linarith
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      · intro heq; rw [heq, hJ2 ux, inner_neg_right, real_inner_self_eq_norm_sq, hnormJ ux]; ring
  · -- (2) U(1) loop-group periodicity, multiplication, energy, and winding number
    intro k m t
    have hderiv : ∀ s : ℝ, HasDerivAt (u1Loop k) (((k : ℝ) : ℂ) * Complex.I * u1Loop k s) s := fun s => by
      unfold u1Loop
      have hl : HasDerivAt (fun u : ℝ => ((k : ℝ) * u : ℝ)) (k : ℝ) s :=
        ((hasDerivAt_id' s).const_mul (k : ℝ)).congr_deriv (mul_one _)
      have hlc : HasDerivAt (fun u : ℝ => (((k : ℝ) * u : ℝ) : ℂ)) (((k : ℝ) : ℂ)) s :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hl
      have harg : HasDerivAt (fun u : ℝ => (((k : ℝ) * u : ℝ) : ℂ) * Complex.I)
          (((k : ℝ) : ℂ) * Complex.I) s :=
        hlc.mul_const Complex.I
      have h := (Complex.hasDerivAt_exp _).scomp s harg
      refine h.congr_deriv ?_
      change (((k : ℝ) : ℂ) * Complex.I) • Complex.exp _ = _
      rw [smul_eq_mul]
    have hnorm_u1 : ∀ s : ℝ, ‖u1Loop k s‖ = 1 := fun s => by
      unfold u1Loop
      rw [Complex.norm_exp]
      have hre : ((((k : ℝ) * s : ℝ) : ℂ) * Complex.I).re = 0 := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [hre, Real.exp_zero]
    have hper : u1Loop k (t + 2 * Real.pi) = u1Loop k t := by
      unfold u1Loop
      have harg : ((((k : ℝ) * (t + 2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) + (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hmul : u1Loop k t * u1Loop m t = u1Loop (k + m) t := by
      unfold u1Loop
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have henergy : (∫ s in (0 : ℝ)..(2 * Real.pi), ‖deriv (u1Loop k) s‖ ^ 2) / (2 * Real.pi) =
        (k : ℝ) ^ 2 := by
      have hcongr : ∀ s : ℝ, ‖deriv (u1Loop k) s‖ ^ 2 = (k : ℝ) ^ 2 := fun s => by
        rw [(hderiv s).deriv, norm_mul, norm_mul, hnorm_u1 s, Complex.norm_I,
            Complex.norm_real, Real.norm_eq_abs, mul_one, mul_one, sq_abs]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
      field_simp [hpi]
    have hwinding : (∫ s in (0 : ℝ)..(2 * Real.pi), deriv (u1Loop k) s / u1Loop k s) =
        (2 * Real.pi : ℝ) * Complex.I * (k : ℂ) := by
      have hcongr : ∀ s : ℝ, deriv (u1Loop k) s / u1Loop k s = ((k : ℝ) : ℂ) * Complex.I := fun s => by
        have hne : u1Loop k s ≠ 0 := Complex.exp_ne_zero _
        rw [(hderiv s).deriv, mul_div_cancel_right₀ _ hne]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      push_cast; ring
    exact ⟨hper, hmul, henergy, hwinding⟩
  · -- (3) SU(n) / CP^n dimension counts
    intro n hn
    exact ⟨Nat.sub_add_cancel (by nlinarith : 1 ≤ n ^ 2), by decide, by decide, by omega⟩
