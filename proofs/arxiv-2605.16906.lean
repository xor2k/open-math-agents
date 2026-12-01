import OMAStatements.S_arxiv_2605_16906

open MeasureTheory OMA.S_arxiv_2605_16906
open scoped BigOperators ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16906.main := by
  intro D d adj f ε hε hbounded x y hxy s hs
  let Δ := sSup (neighborDistances adj f)
  let b := Δ / ε
  change laplaceRelease b (f x) s ≤ ENNReal.ofReal (Real.exp ε) * laplaceRelease b (f y) s
  have hΔ : 0 ≤ Δ := le_csSup hbounded (Set.mem_insert _ _)
  have hdist : l1Dist (f x) (f y) ≤ Δ :=
    le_csSup hbounded (Set.mem_insert_of_mem _ ⟨x, y, hxy, rfl⟩)
  have hscale : b * ε = Δ := div_mul_cancel₀ Δ hε.ne'
  by_cases hb : b = 0
  · have hΔzero : Δ = 0 := by simpa [hb] using hscale.symm
    rw [hΔzero] at hdist
    have hcenters : f x = f y := by
      funext i
      have hcoord : |f x i - f y i| ≤ l1Dist (f x) (f y) :=
        Finset.single_le_sum (fun j _ => abs_nonneg (f x j - f y j)) (Finset.mem_univ i)
      exact sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (hcoord.trans hdist) (abs_nonneg _)))
    rw [← hcenters]
    have hfactor : 1 ≤ ENNReal.ofReal (Real.exp ε) := by
      simpa only [Real.exp_zero, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hε.le)
    simpa only [one_mul] using mul_le_mul_left hfactor (laplaceRelease b (f x) s)
  · have hbpos : 0 < b := lt_of_le_of_ne (div_nonneg hΔ hε.le) (Ne.symm hb)
    have hdensity (z : Fin d → ℝ) :
        laplaceDensity b (f x) z ≤ ENNReal.ofReal (Real.exp ε) * laplaceDensity b (f y) z := by
      have htriangle : l1Dist z (f y) ≤ l1Dist z (f x) + l1Dist (f x) (f y) := by
        unfold l1Dist
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        rw [← sub_add_sub_cancel (z i) (f x i) (f y i)]
        exact abs_add_le _ _
      have hdiv : l1Dist z (f y) / b ≤ l1Dist z (f x) / b + ε := by
        apply (div_le_iff₀ hbpos).2
        rw [add_mul, div_mul_cancel₀ _ hb, mul_comm ε b, hscale]
        exact htriangle.trans (add_le_add_right hdist _)
      have hexponent : -l1Dist z (f x) / b ≤ ε + -l1Dist z (f y) / b := by
        simp only [neg_div]
        linarith
      unfold laplaceDensity
      rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
      apply ENNReal.ofReal_le_ofReal
      calc
        (2 * b)⁻¹ ^ d * Real.exp (-l1Dist z (f x) / b) ≤
            (2 * b)⁻¹ ^ d * Real.exp (ε + -l1Dist z (f y) / b) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by positivity)
        _ = Real.exp ε * ((2 * b)⁻¹ ^ d * Real.exp (-l1Dist z (f y) / b)) := by
          rw [Real.exp_add, mul_left_comm]
    simp only [laplaceRelease, if_neg hb, withDensity_apply _ hs]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hdensity
