import OMAStatements.S_mo_421899
import Mathlib

open MeasureTheory OMA.S_mo_421899

theorem OMA.solution : type_of% @OMA.S_mo_421899.main := by
  intro n f
  let E := EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let k : ℕ := n + 1
  let W : E → ℝ := fun y => ((1 + ‖y‖) ^ k)⁻¹
  let A : ℝ := 2 ^ k *
    (Finset.Iic (k, 1)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  have hW : Integrable W := by
    have hdim : (Module.finrank ℝ E : ℝ) < (k : ℝ) := by
      dsimp [E, k]
      simp
    have hpow (y : E) : (1 + ‖y‖) ^ (-(k : ℝ)) = W y := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    simpa only [hpow] using (integrable_one_add_norm (μ := volume) hdim)
  have hA (j : ℕ) (hj : j ≤ 1) (x : F) :
      (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ j f x‖ ≤ A := by
    exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 1)) le_rfl hj f x
  have hdecay (j : ℕ) (hj : j ≤ 1) (x : F) (y : E) (hxy : ‖y‖ ≤ ‖x‖) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ A * W y := by
    dsimp [W]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ = (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ j f x‖ := mul_comm _ _
      _ ≤ (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ j f x‖ := by gcongr
      _ ≤ A := hA j hj x
  have horth (w : F) (ι : E →ₗᵢ[ℝ] F) (hι : ∀ y, inner ℝ (ι y) w = 0)
      (s : ℝ) (y : E) : ‖y‖ ≤ ‖s • w + ι y‖ := by
    have hinner : inner ℝ (ι y) (s • w) = 0 := by simp [inner_smul_right, hι]
    have hsq : ‖s • w + ι y‖ ^ 2 = ‖y‖ ^ 2 + ‖s • w‖ ^ 2 := by
      rw [add_comm (s • w)]
      simpa only [pow_two, ι.norm_map] using norm_add_sq_eq_norm_sq_add_norm_sq_real hinner
    nlinarith [norm_nonneg y, norm_nonneg (s • w + ι y), sq_nonneg ‖s • w‖]
  have hbound (w : F) (ι : E →ₗᵢ[ℝ] F) (hι : ∀ y, inner ℝ (ι y) w = 0)
      (s : ℝ) (y : E) : ‖f (s • w + ι y)‖ ≤ A * W y := by
    simpa only [norm_iteratedFDeriv_zero] using
      hdecay 0 (by decide) (s • w + ι y) y (horth w ι hι s y)
  let M := ∫ y : E, A * W y
  have hweight : Integrable (fun y => A * W y) := hW.const_mul A
  refine ⟨⟨M, ?_⟩, ⟨1, max 1 M, zero_lt_one, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩⟩
  · intro w _ ι hι b
    rw [radonTransform, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hweight (ae_of_all _ (hbound w ι hι b))
  · intro w hw ι hι b b'
    have hint (s : ℝ) : Integrable (fun y : E => f (s • w + ι y)) := by
      have hcont : Continuous (fun y : E => f (s • w + ι y)) :=
        f.continuous.comp (continuous_const.add ι.continuous)
      exact hweight.mono' hcont.aestronglyMeasurable (ae_of_all _ (hbound w ι hι s))
    -- Bound the offset derivative and apply the mean value inequality
    -- (adapted from `support_from_fourier_first_moment` in proofs/Erdos88.erdos_88.variants.kwan_sah_sauermann_sawhney.lean).
    have hdiff (y : E) :
        ‖f (b' • w + ι y) - f (b • w + ι y)‖ ≤ (A * W y) * |b' - b| := by
      have hderiv (s : ℝ) : HasDerivAt (fun t : ℝ => f (t • w + ι y))
          (fderiv ℝ f (s • w + ι y) w) s := by
        have hline : HasDerivAt (fun t : ℝ => t • w + ι y) w s := by
          simpa only [id_eq, one_smul] using
            (((hasDerivAt_id s).smul_const w).add_const (ι y))
        exact f.differentiableAt.hasFDerivAt.comp_hasDerivAt s hline
      have hderivBound (s : ℝ) : ‖fderiv ℝ f (s • w + ι y) w‖ ≤ A * W y := by
        calc
          _ ≤ ‖fderiv ℝ f (s • w + ι y)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ A * W y := by
            rw [hw, mul_one]
            simpa only [norm_iteratedFDeriv_one] using
              hdecay 1 le_rfl (s • w + ι y) y (horth w ι hι s y)
      rw [← Real.norm_eq_abs]
      exact (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ => (hderiv s).hasDerivWithinAt) (fun s _ => hderivBound s)
        (Set.mem_univ b) (Set.mem_univ b')
    rw [Real.rpow_one, radonTransform, radonTransform, ← integral_sub (hint b') (hint b),
      ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ y : E, (A * W y) * ‖b' - b‖ := by
        apply norm_integral_le_of_norm_le (hweight.mul_const _)
        exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hdiff y
      _ = M * ‖b' - b‖ := integral_mul_const _ _
      _ ≤ max 1 M * ‖b' - b‖ := mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
