import OMAStatements.S_mo_72522
import Mathlib

open OMA.S_mo_72522

theorem OMA.solution : type_of% @OMA.S_mo_72522.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Pants decomposition counts
    intro g hg; dsimp only; omega
  · -- (2) Hyperbolic twist matrix group law and injectivity
    intro τ τ₁ τ₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two]; simp [twistMat, ← Real.exp_add]; ring_nf
    · ext i j; fin_cases i <;> fin_cases j <;> simp [twistMat]
    · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [twistMat, ← Real.exp_add] <;> ring_nf
    · constructor
      · intro h
        have h00 : twistMat τ₁ 0 0 = twistMat τ₂ 0 0 := by rw [h]
        simp [twistMat] at h00
        linarith
      · intro h; rw [h]
  · -- (3) Trace = 2 cosh(l/2) and length injectivity
    intro l₁ l₂ hl1 hl2
    have htr : ∀ l : ℝ, Matrix.trace (twistMat l) = 2 * Real.cosh (l / 2) := fun l => by
      simp [Matrix.trace, Matrix.diag, twistMat, Real.cosh_eq]; ring
    refine ⟨htr l₁, ?_, ?_⟩
    · rw [htr l₁]
      have : 1 < Real.cosh (l₁ / 2) := by
        rw [Real.one_lt_cosh]; linarith
      linarith
    · rw [htr l₁, htr l₂]
      constructor
      · intro h
        have hch : Real.cosh (l₁ / 2) = Real.cosh (l₂ / 2) := by linarith
        rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg] at hch
        set u : ℝ := Real.exp (l₁ / 2)
        set v : ℝ := Real.exp (l₂ / 2)
        have hu : 1 < u := Real.one_lt_exp_iff.mpr (by linarith)
        have hv : 1 < v := Real.one_lt_exp_iff.mpr (by linarith)
        have hfac : (u - v) * (u * v - 1) = 0 := by
          field_simp [show u ≠ 0 by linarith, show v ≠ 0 by linarith] at hch
          linarith
        have hgt : 0 < u * v - 1 := by nlinarith
        have huv : u = v := by
          have := (mul_eq_zero.mp hfac).resolve_right hgt.ne'
          linarith
        have := Real.exp_injective huv
        linarith
      · intro h; rw [h]
  · -- (4) 1D removable singularity theorem via MVT
    intro h L hcont hdiff hlim
    rw [hasDerivAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
    intro ε hε
    obtain ⟨δ₁, hδ1, hbd1⟩ := hlim (ε / 2) (by linarith)
    have hdiff_ev : ∀ᶠ x in nhdsWithin (0 : ℝ) {0}ᶜ, DifferentiableAt ℝ h x := hdiff
    obtain ⟨δ₂, hδ2, hbd2⟩ := Metric.mem_nhdsWithin_iff.mp hdiff_ev
    refine ⟨min δ₁ δ₂, lt_min hδ1 hδ2, fun x hx0 hxd => ?_⟩
    have hxd1 : dist x 0 < δ₁ := lt_of_lt_of_le hxd (min_le_left _ _)
    have hxd2 : dist x 0 < δ₂ := lt_of_lt_of_le hxd (min_le_right _ _)
    rw [Real.dist_eq, sub_zero] at hxd1 hxd2
    have hne : x ≠ 0 := hx0
    have hslope_bound : ∃ c : ℝ, c ≠ 0 ∧ |c| < |x| ∧ slope h 0 x = deriv h c := by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hc_cont : ContinuousOn h (Set.Icc x 0) := fun z hz => by
          by_cases hz0 : z = 0
          · subst hz0; exact hcont.continuousWithinAt
          · have hzd : dist z 0 < δ₂ := by
              rw [Real.dist_eq, sub_zero, abs_lt]
              have hx2 := abs_lt.mp hxd2
              exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
            exact (hbd2 ⟨hzd, hz0⟩).continuousAt.continuousWithinAt
        have hc_diff : DifferentiableOn ℝ h (Set.Ioo x 0) := fun z hz => by
          have hz0 : z ≠ 0 := ne_of_lt hz.2
          have hzd : dist z 0 < δ₂ := by
            rw [Real.dist_eq, sub_zero, abs_lt]
            have hx2 := abs_lt.mp hxd2
            exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
          exact (hbd2 ⟨hzd, hz0⟩).differentiableWithinAt
        obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope h hneg hc_cont hc_diff
        refine ⟨c, ne_of_lt hc.2, ?_, ?_⟩
        · rw [abs_of_neg (hc.2), abs_of_neg hneg]; linarith [hc.1]
        · rw [hmv, slope_def_field]
          field_simp [hneg.ne]; ring
      · have hc_cont : ContinuousOn h (Set.Icc 0 x) := fun z hz => by
          by_cases hz0 : z = 0
          · subst hz0; exact hcont.continuousWithinAt
          · have hzd : dist z 0 < δ₂ := by
              rw [Real.dist_eq, sub_zero, abs_lt]
              have hx2 := abs_lt.mp hxd2
              exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
            exact (hbd2 ⟨hzd, hz0⟩).continuousAt.continuousWithinAt
        have hc_diff : DifferentiableOn ℝ h (Set.Ioo 0 x) := fun z hz => by
          have hz0 : z ≠ 0 := ne_of_gt hz.1
          have hzd : dist z 0 < δ₂ := by
            rw [Real.dist_eq, sub_zero, abs_lt]
            have hx2 := abs_lt.mp hxd2
            exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
          exact (hbd2 ⟨hzd, hz0⟩).differentiableWithinAt
        obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope h hpos hc_cont hc_diff
        refine ⟨c, ne_of_gt hc.1, ?_, ?_⟩
        · rw [abs_of_pos hc.1, abs_of_pos hpos]; linarith [hc.2]
        · rw [hmv, slope_def_field]
    obtain ⟨c, hc_ne, hc_abs, hsc⟩ := hslope_bound
    have hcd1 : dist c 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]; linarith
    have hdb := hbd1 hc_ne hcd1
    rw [Real.dist_eq] at hdb ⊢
    rw [hsc]; linarith
