import OMAReductions.R_Bloch_blochConstant_exact_value_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1.H1 := by
  unfold OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1.H1
  intro h2
  set A := Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3)) with hA
  have hApos : 0 < A := by
    have h1 := Real.Gamma_pos_of_pos (show (0:ℝ) < 1 / 3 by norm_num)
    have h2 := Real.Gamma_pos_of_pos (show (0:ℝ) < 11 / 12 by norm_num)
    have h3 := Real.Gamma_pos_of_pos (show (0:ℝ) < 1 / 4 by norm_num)
    have h4 : 0 < Real.sqrt (1 + Real.sqrt 3) := Real.sqrt_pos.mpr (by positivity)
    positivity
  unfold Bloch.blochConstant
  set T := {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) → deriv f 0 = 1 →
    ∃ S, IsOpen S ∧ S ⊆ Metric.ball 0 1 ∧ ∃ x, f '' S = Metric.ball x B ∧ Set.InjOn f S} with hT
  have hbdd : BddAbove T := by
    refine ⟨1, fun B hB => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨S, -, hS, x, hfx, -⟩ := hB id differentiableOn_id (by simp)
    rw [Set.image_id] at hfx
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 + B) / 2 := ⟨_, rfl⟩
    have hp : x + (r : ℂ) ∈ Metric.ball x B := by
      rw [Metric.mem_ball, dist_eq_norm]; simp
      rw [abs_of_pos (by rw [hr]; linarith)]; linarith
    have hm : x - (r : ℂ) ∈ Metric.ball x B := by
      rw [Metric.mem_ball, dist_eq_norm]; simp
      rw [abs_of_pos (by rw [hr]; linarith)]; linarith
    rw [← hfx] at hp hm
    have a1 := hS hp
    have a2 := hS hm
    rw [mem_ball_zero_iff] at a1 a2
    have : ‖(x + (r : ℂ)) - (x - (r : ℂ))‖ < 2 := by
      calc _ ≤ ‖x + (r : ℂ)‖ + ‖x - (r : ℂ)‖ := norm_sub_le _ _
        _ < 2 := by linarith
    have e : (x + (r : ℂ)) - (x - (r : ℂ)) = ((2 * r : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by rw [hr]; linarith)] at this
    linarith
  have hmem : ∀ B, 0 < B → B < A → B ∈ T := by
    intro B hB hBA f hf hd
    obtain ⟨S, hSo, hS, x, hfx, hinj⟩ := h2 B hB hBA (fun z => f z - f 0)
      (hf.sub_const _) (by simp) (by rw [deriv_sub_const]; exact hd)
    refine ⟨S, hSo, hS, x + f 0, ?_, ?_⟩
    · ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have : f z - f 0 ∈ Metric.ball x B := hfx ▸ ⟨z, hz, rfl⟩
        rw [Metric.mem_ball, dist_eq_norm] at this ⊢
        convert this using 2; ring
      · intro hw
        have : w - f 0 ∈ Metric.ball x B := by
          rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
          convert hw using 2; ring
        rw [← hfx] at this
        obtain ⟨z, hz, hzw⟩ := this
        exact ⟨z, hz, by simpa using hzw⟩
    · intro a ha b hb hab
      exact hinj ha hb (by simp [hab])
  by_contra hc
  rw [not_le] at hc
  set B := (max (sSup T) 0 + A) / 2
  have hB0 : 0 < B := by have := le_max_right (sSup T) 0; positivity
  have hBA : B < A := by
    have : max (sSup T) 0 < A := max_lt hc hApos
    simp only [B]; linarith
  have hBs : sSup T < B := by
    have := le_max_left (sSup T) 0
    simp only [B]; linarith
  have := le_csSup hbdd (hmem B hB0 hBA)
  linarith
