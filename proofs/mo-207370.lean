import OMAStatements.S_mo_207370

open MeasureTheory Set OMA.S_mo_207370

theorem OMA.solution : type_of% @OMA.S_mo_207370.main := by
  intro I hI k G _ _ hk _ _ hG _ F₁ F₂ hF₁ hF₂
  have hI_meas : MeasurableSet I := hI.ordConnected.measurableSet
  have hk_anti (y : ℝ) (hy : y ∈ I) : AntitoneOn (fun x => k x y) I := by
    obtain ⟨hdiff, hneg⟩ := hk y hy
    apply antitoneOn_of_deriv_nonpos hI hdiff.continuousOn (hdiff.mono interior_subset)
    intro x hx
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
    exact (hneg x (interior_subset hx)).le
  -- The derivative sign and the integral equation give opposite monotonicities.
  have solution_eq (F : ℝ → ℝ) (hF : IsSolution I k G F) : EqOn F (fun _ => G 0) I := by
    obtain ⟨hdiff, hnonneg, hint, heq⟩ := hF
    have hmono : MonotoneOn F I := by
      apply monotoneOn_of_deriv_nonneg hI hdiff.continuousOn (hdiff.mono interior_subset)
      intro x hx
      rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
      exact hnonneg x (interior_subset hx)
    have hanti : AntitoneOn F I := by
      intro a ha b hb hab
      rw [heq b hb, heq a ha]
      apply hG
      apply setIntegral_mono_on (hint b hb) (hint a ha) hI_meas
      intro y hy
      exact mul_le_mul_of_nonneg_right (hk_anti y hy ha hb hab) (hnonneg y hy)
    intro x hx
    have hconst : EqOn F (fun _ => F x) I := by
      intro y hy
      rcases le_total y x with hyx | hxy
      · exact le_antisymm (hmono hy hx hyx) (hanti hy hx hyx)
      · exact le_antisymm (hanti hx hy hxy) (hmono hx hy hxy)
    have hzero (y : ℝ) (hy : y ∈ I) : derivWithin F I y = 0 := by
      rw [derivWithin_congr hconst (hconst hy)]
      simp
    have hIntegral : (∫ y in I, k x y * derivWithin F I y) = 0 := by
      calc
        (∫ y in I, k x y * derivWithin F I y) = ∫ _ in I, (0 : ℝ) :=
          setIntegral_congr_fun hI_meas (fun y hy => by rw [hzero y hy, mul_zero])
        _ = 0 := integral_zero _ _
    rw [heq x hx, hIntegral]
  exact (solution_eq F₁ hF₁).trans (solution_eq F₂ hF₂).symm
