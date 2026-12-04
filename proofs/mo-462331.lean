import OMAStatements.S_mo_462331

open OMA.S_mo_462331

theorem OMA.solution : type_of% @OMA.S_mo_462331.main := by
  intro T _ f fs _ _ lam _ hpaths htimes t ht
  change ¬ ContinuousAt f t at ht
  rw [Metric.continuousAt_iff] at ht
  push Not at ht
  obtain ⟨ε, hε, hsep⟩ := ht
  refine ⟨fun n => lam n t, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (Metric.tendstoUniformly_iff.1 htimes δ hδ)
    refine ⟨N, fun n hn => ?_⟩
    change dist (↑(lam n t) : ℝ) (↑t : ℝ) < δ
    rw [dist_comm]
    exact hN n hn t
  · filter_upwards [Metric.tendstoUniformly_iff.1 hpaths (ε / 3) (by linarith)] with n hn
    intro hc
    have hg : ContinuousAt (fun s => fs n (lam n s)) t :=
      hc.comp (lam n).continuous.continuousAt
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hg (ε / 3) (by linarith)
    obtain ⟨s, hs, hfar⟩ := hsep δ hδ
    have h₁ := hn s
    have h₂ := hclose hs
    have h₃ := hn t
    have ha := dist_triangle (f s) (fs n (lam n s)) (f t)
    have hb := dist_triangle (fs n (lam n s)) (fs n (lam n t)) (f t)
    rw [dist_comm] at h₃
    linarith only [h₁, h₂, h₃, ha, hb, hfar]
