import OMAStatements.S_mo_184327
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184327.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N γ₁ γ₂ h1 h2
    have hc : (γ₁ * γ₂).1 1 0 = γ₁.1 1 0 * γ₂.1 0 0 + γ₁.1 1 1 * γ₂.1 1 0 := by
      change (γ₁.1 * γ₂.1) 1 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hd : (γ₁ * γ₂).1 1 1 = γ₁.1 1 0 * γ₂.1 0 1 + γ₁.1 1 1 * γ₂.1 1 1 := by
      change (γ₁.1 * γ₂.1) 1 1 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h1z : (γ₁.1 1 0 : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr h1
    have hdet : γ₁.1 0 0 * γ₁.1 1 1 - γ₁.1 0 1 * γ₁.1 1 0 = 1 := by
      have := γ₁.2; rwa [Matrix.det_fin_two] at this
    refine ⟨?_, ?_, ?_⟩
    · rw [hc]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
    · rw [hd]; push_cast; rw [h1z, zero_mul, zero_add]
    · have hz := congrArg (fun x : ℤ ↦ (x : ZMod N)) hdet
      push_cast at hz
      rw [h1z, mul_zero, sub_zero] at hz
      exact isUnit_iff_exists_inv.mpr ⟨(γ₁.1 0 0 : ZMod N), by rw [mul_comm]; exact hz⟩
  · intro α φ ε hε h z
    have hz := h z
    rw [hε] at hz
    have h2 : (2 : ℂ) * φ z = 0 := by linear_combination hz
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro v C F hC hbd
    set c := v / (4 * Real.pi)
    have hdiff : Filter.Tendsto (fun T : ℝ ↦ F T / T - c) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ (4 * C) / Real.sqrt (Real.sqrt T)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
        have hTpos : 0 < T := by linarith
        have hlog_bd : Real.log T ≤ 4 * Real.sqrt (Real.sqrt T) := by
          have hqpos : 0 < Real.sqrt (Real.sqrt T) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hTpos)
          have h4 : (Real.sqrt (Real.sqrt T)) ^ 4 = T := by
            calc (Real.sqrt (Real.sqrt T)) ^ 4 = ((Real.sqrt (Real.sqrt T)) ^ 2) ^ 2 := by ring
              _ = (Real.sqrt T) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg T)]
              _ = T := Real.sq_sqrt hTpos.le
          calc Real.log T = Real.log ((Real.sqrt (Real.sqrt T)) ^ 4) := by rw [h4]
            _ = 4 * Real.log (Real.sqrt (Real.sqrt T)) := by rw [Real.log_pow]; norm_num
            _ ≤ 4 * (Real.sqrt (Real.sqrt T) - 1) := by linarith [Real.log_le_sub_one_of_pos hqpos]
            _ ≤ 4 * Real.sqrt (Real.sqrt T) := by linarith
        rw [Real.norm_eq_abs, show F T / T - c = (F T - c * T) / T by field_simp [hTpos.ne'],
          abs_div, abs_of_pos hTpos]
        have hs := Real.sqrt_pos.mpr hTpos
        have hq := Real.sqrt_pos.mpr hs
        have hsq1 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTpos.le
        have hsq2 : Real.sqrt (Real.sqrt T) * Real.sqrt (Real.sqrt T) = Real.sqrt T :=
          Real.mul_self_sqrt hs.le
        calc |F T - c * T| / T ≤ (C * Real.sqrt T * Real.log T) / T :=
              div_le_div_of_nonneg_right (hbd T hT) hTpos.le
          _ ≤ (C * Real.sqrt T * (4 * Real.sqrt (Real.sqrt T))) / T := by
              apply div_le_div_of_nonneg_right _ hTpos.le
              exact mul_le_mul_of_nonneg_left hlog_bd (mul_nonneg hC hs.le)
          _ = (4 * C) / Real.sqrt (Real.sqrt T) := by
              calc (C * Real.sqrt T * (4 * Real.sqrt (Real.sqrt T))) / T
                  = (C * Real.sqrt T * (4 * Real.sqrt (Real.sqrt T))) / (Real.sqrt T * Real.sqrt T) := by rw [hsq1]
                _ = (4 * C * Real.sqrt (Real.sqrt T)) / (Real.sqrt (Real.sqrt T) * Real.sqrt (Real.sqrt T)) := by
                    rw [hsq2]; field_simp [hs.ne']
                _ = (4 * C) / Real.sqrt (Real.sqrt T) := by field_simp [hq.ne']
      · have hsqrt : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b
          refine ⟨max b 0 ^ 2, fun T hT ↦ ?_⟩
          have := Real.sqrt_le_sqrt hT
          rw [Real.sqrt_sq (le_max_right b 0)] at this
          exact le_trans (le_max_left b 0) this
        exact tendsto_const_nhds.div_atTop (hsqrt.comp hsqrt)
    simpa using hdiff.add_const c
