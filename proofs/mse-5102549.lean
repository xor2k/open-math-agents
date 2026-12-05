import OMAStatements.S_mse_5102549

open OMA.S_mse_5102549

theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hcont hper r hr hrho
  let f : ℝ → ℝ := fun s => rho (s + Real.pi / 2) - rho s
  have hf : Continuous f :=
    (hcont.comp (continuous_id.add continuous_const)).sub hcont
  have hhalf : 0 ≤ Real.pi / 2 := by positivity
  have hneg : f (Real.pi / 2) = -f 0 := by
    have hpi : rho Real.pi = rho 0 := by simpa only [zero_add] using hper 0
    dsimp [f]
    rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, zero_add, hpi]
    ring
  have hz : (0 : ℝ) ∈ f '' Set.Icc 0 (Real.pi / 2) := by
    rcases le_total (f 0) 0 with h | h
    · exact intermediate_value_Icc hhalf hf.continuousOn ⟨h, by rw [hneg]; linarith⟩
    · exact intermediate_value_Icc' hhalf hf.continuousOn ⟨by rw [hneg]; linarith, h⟩
  obtain ⟨t, _, ht⟩ := hz
  have heq : rho (t + Real.pi / 2) = rho t := sub_eq_zero.mp ht
  have hturn (s : ℝ) (hs : rho (s + Real.pi / 2) = rho s) :
      point rho (s + Real.pi / 2) = quarterTurn (point rho s) := by
    simp [point, quarterTurn, hs, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_neg]
  have ha : (t + Real.pi / 2) + Real.pi / 2 = t + Real.pi := by ring
  have hb : (t + Real.pi / 2) + Real.pi = t + 3 * Real.pi / 2 := by ring
  have hc : (t + Real.pi) + Real.pi / 2 = t + 3 * Real.pi / 2 := by ring
  have h1 := hturn t heq
  have h2 := hturn (t + Real.pi / 2) (by rw [ha, hper t, heq])
  rw [ha] at h2
  have h3 := hturn (t + Real.pi)
    (by rw [hc, ← hb, hper (t + Real.pi / 2), hper t, heq])
  rw [hc] at h3
  refine ⟨t, h1, h2, h3, ?_⟩
  rw [h1]
  simp only [sqDist, point, quarterTurn, Prod.fst, Prod.snd]
  calc
    2 * r ^ 2 ≤ 2 * (rho t) ^ 2 := by
      have hh := hrho t
      have hm := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ rho t + r by linarith)
      nlinarith
    _ = 2 * (rho t) ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
      rw [Real.sin_sq_add_cos_sq, mul_one]
    _ = _ := by ring
