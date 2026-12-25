import OMAStatements.S_mo_458418
import Mathlib

open OMA.S_mo_458418

theorem OMA.solution : type_of% @OMA.S_mo_458418.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Time-reversal involution and derivatives
    intro X T t
    refine ⟨by dsimp only; congr 1; ring, fun hX => ?_, fun hX hd2 => ?_⟩
    · have hin : HasDerivAt (fun τ : ℝ => T - τ) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub T
      have h := hX.hasDerivAt.comp t hin
      have hv : deriv X (T - t) * -1 = -deriv X (T - t) := by ring
      exact (hv ▸ h).deriv
    · have hcont : Continuous (fun τ : ℝ => T - τ) := by fun_prop
      have hd1 : deriv (fun τ : ℝ => X (T - τ)) =ᶠ[nhds t]
          fun τ : ℝ => -deriv X (T - τ) := by
        filter_upwards [hcont.continuousAt.eventually hX] with τ hτ
        have hin : HasDerivAt (fun u : ℝ => T - u) (-1) τ := by
          simpa using (hasDerivAt_id' τ).const_sub T
        have h := hτ.hasDerivAt.comp τ hin
        have hv : deriv X (T - τ) * -1 = -deriv X (T - τ) := by ring
        exact (hv ▸ h).deriv
      rw [hd1.deriv_eq]
      have hin : HasDerivAt (fun u : ℝ => T - u) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub T
      have h := (hd2.hasDerivAt.comp t hin).fun_neg
      have hv : -(deriv (deriv X) (T - t) * -1) = deriv (deriv X) (T - t) := by ring
      exact (hv ▸ h).deriv
  · -- (2) Gaussian positivity, score function, and derivative
    intro s x hs
    have hpref_pos : 0 < (Real.sqrt (2 * Real.pi) * s)⁻¹ := by positivity
    have hpos : 0 < gaussPdf s x := mul_pos hpref_pos (Real.exp_pos _)
    have hlog_eq : (fun y : ℝ => Real.log (gaussPdf s y)) =
        fun y : ℝ => Real.log ((Real.sqrt (2 * Real.pi) * s)⁻¹) - y ^ 2 / (2 * s ^ 2) :=
      funext fun y => by
        unfold gaussPdf
        rw [Real.log_mul hpref_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hscore : HasDerivAt (fun y : ℝ => Real.log (gaussPdf s y)) (-x / s ^ 2) x := by
      rw [hlog_eq]
      have h := ((hasDerivAt_pow 2 x).div_const (2 * s ^ 2)).const_sub
        (Real.log ((Real.sqrt (2 * Real.pi) * s)⁻¹))
      have hv : -((2 : ℕ) * x ^ (2 - 1) / (2 * s ^ 2)) = -x / s ^ 2 := by
        push_cast; field_simp [hs.ne']
      rwa [hv] at h
    have hd_pdf : HasDerivAt (gaussPdf s) ((-x / s ^ 2) * gaussPdf s x) x := by
      have hin : HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * s ^ 2)) (-x / s ^ 2) x := by
        have h := ((hasDerivAt_pow 2 x).fun_neg).div_const (2 * s ^ 2)
        have hv : -((2 : ℕ) * x ^ (2 - 1)) / (2 * s ^ 2) = -x / s ^ 2 := by
          push_cast; field_simp [hs.ne']
        rwa [hv] at h
      have h := (hin.exp).const_mul ((Real.sqrt (2 * Real.pi) * s)⁻¹)
      have hv : (Real.sqrt (2 * Real.pi) * s)⁻¹ * (Real.exp (-(x ^ 2) / (2 * s ^ 2)) * (-x / s ^ 2)) =
          (-x / s ^ 2) * gaussPdf s x := by unfold gaussPdf; ring
      rwa [hv] at h
    exact ⟨hpos, hscore, hd_pdf⟩
  · -- (3) Ornstein-Uhlenbeck zero current and exact time-reversibility
    intro θ D x hθ hD
    dsimp only
    have hsq : Real.sqrt (D / θ) ^ 2 = D / θ := Real.sq_sqrt (div_pos hD hθ).le
    rw [hsq]
    have hsc : -x / (D / θ) = -(θ * x) / D := by field_simp [hθ.ne', hD.ne']
    rw [hsc]
    exact ⟨by field_simp [hD.ne']; ring, by field_simp [hD.ne']; ring⟩
  · -- (4) Gelfand triple duality Cauchy-Schwarz bound
    intro V H _ _ _ _ ι C _ hbd v h
    calc |inner ℝ (ι v) h| ≤ ‖ι v‖ * ‖h‖ := abs_real_inner_le_norm (ι v) h
      _ ≤ (C * ‖v‖) * ‖h‖ := mul_le_mul_of_nonneg_right (hbd v) (norm_nonneg h)
      _ = C * ‖h‖ * ‖v‖ := by ring
