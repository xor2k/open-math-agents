import OMAStatements.S_mo_355738

open Filter

/-- The zero set of the convex function `(x, y) ↦ x + |y|` is the graph of
`y ↦ -|y|`, whose one-sided slopes at zero rule out both conclusions. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355738.main) := by
  intro h
  let F : ℝ × ℝ → ℝ := fun p => p.1 + |p.2|
  have hconvex : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro p _ q _ a b ha hb _
    change a * p.1 + b * q.1 + |a * p.2 + b * q.2| ≤
      a * (p.1 + |p.2|) + b * (q.1 + |q.2|)
    have habs := abs_add_le (a * p.2) (b * q.2)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at habs
    linarith
  have hsupport (p : ℝ × ℝ) :
      ∃ a b : ℝ, ∀ q : ℝ × ℝ, F p + a * (q.1 - p.1) + b * (q.2 - p.2) ≤ F q := by
    by_cases hp : 0 ≤ p.2
    · refine ⟨1, 1, fun q => ?_⟩
      simp only [F, abs_of_nonneg hp, one_mul]
      linarith [le_abs_self q.2]
    · refine ⟨1, -1, fun q => ?_⟩
      simp only [F, abs_of_neg (lt_of_not_ge hp), one_mul, neg_mul]
      linarith [neg_le_abs q.2]
  have hderiv : HasDerivAt (fun x => F (x, 0)) 1 0 := by
    simpa [F] using (hasDerivAt_id' (0 : ℝ))
  have hzero (y : ℝ) : ∃! x : ℝ, F (x, y) = 0 := by
    refine ⟨-|y|, by simp [F], fun x hx => ?_⟩
    change x + |y| = 0 at hx
    linarith
  obtain ⟨g, hg, hregular⟩ := h F hconvex hsupport (by simp [F]) hderiv hzero
  have hroot : g =ᶠ[nhds 0] (fun y : ℝ => -|y|) := hg.mono fun y hy => by
    change g y + |y| = 0 at hy
    linarith
  rcases hregular with hd | ⟨s, hs⟩
  · have hdiff := (hd.congr_of_eventuallyEq hroot.symm).neg
    exact not_differentiableAt_abs_zero (by simpa only [Pi.neg_def, neg_neg] using hdiff)
  · have hg0 : g 0 = 0 := by simpa using hroot.self_of_nhds
    have hslope : ∀ᶠ y : ℝ in nhds 0, s * y ≤ -|y| := by
      filter_upwards [hs, hroot] with y hy hry
      simpa only [hg0, zero_add, hry] using hy
    obtain ⟨u, hu, hsu⟩ := hslope.exists_gt
    obtain ⟨v, hv, hsv⟩ := hslope.exists_lt
    have hupper : s ≤ -1 := by
      apply (mul_le_mul_iff_left₀ hu).mp
      simpa only [abs_of_pos hu, neg_one_mul] using hsu
    have hlower : 1 ≤ s := by
      apply (mul_le_mul_right_of_neg hv).mp
      rw [abs_of_neg hv, neg_neg] at hsv
      simpa only [one_mul] using hsv
    linarith
