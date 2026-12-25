import OMAStatements.S_mo_240055

/-!
Source: https://mathoverflow.net/questions/240055
Credit: @Kay0k1

Asymptotic scaling contradiction from Zagier's horocycle equidistribution error bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_240055.main := by
  intro σ ε c C f hε hc hC hσ hlow hup
  have h12 : σ < 1 / 2 := by linarith
  have hpos1 : 0 < 1 - 2 * σ := by linarith
  have hpos2 : 0 < 1 / 2 - ε - σ := by linarith
  have hcombine : ∀ y : ℝ, 0 < y → y ≤ 1 →
      1 ≤ c * y ^ (1 - 2 * σ) + C * y ^ (1 / 2 - ε - σ) := by
    intro y hy hy1
    have hys : 0 < y ^ σ := Real.rpow_pos_of_pos hy σ
    have hle : y ^ σ - c * y ^ (1 - σ) ≤ C * y ^ (1 / 2 - ε) := le_trans (hlow y hy hy1) (hup y hy hy1)
    have hadd : y ^ σ ≤ c * y ^ (1 - σ) + C * y ^ (1 / 2 - ε) := by linarith
    have hdiv : 1 ≤ (c * y ^ (1 - σ) + C * y ^ (1 / 2 - ε)) / y ^ σ := by
      rwa [le_div_iff₀ hys, one_mul]
    calc 1 ≤ (c * y ^ (1 - σ) + C * y ^ (1 / 2 - ε)) / y ^ σ := hdiv
      _ = c * (y ^ (1 - σ) / y ^ σ) + C * (y ^ (1 / 2 - ε) / y ^ σ) := by ring
      _ = c * y ^ (1 - σ - σ) + C * y ^ (1 / 2 - ε - σ) := by
        rw [← Real.rpow_sub hy, ← Real.rpow_sub hy]
      _ = c * y ^ (1 - 2 * σ) + C * y ^ (1 / 2 - ε - σ) := by ring_nf
  have ht1 : Filter.Tendsto (fun y : ℝ => c * y ^ (1 - 2 * σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h : Continuous (fun y : ℝ => y ^ (1 - 2 * σ)) := by
      exact continuous_id.rpow_const (fun _ => Or.inr hpos1.le)
    have h' : Filter.Tendsto (fun y : ℝ => y ^ (1 - 2 * σ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : (0 : ℝ) ^ (1 - 2 * σ) = 0 := Real.zero_rpow hpos1.ne'
      simpa [h0] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h'.const_mul c
  have ht2 : Filter.Tendsto (fun y : ℝ => C * y ^ (1 / 2 - ε - σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h : Continuous (fun y : ℝ => y ^ (1 / 2 - ε - σ)) := by
      exact continuous_id.rpow_const (fun _ => Or.inr hpos2.le)
    have h' : Filter.Tendsto (fun y : ℝ => y ^ (1 / 2 - ε - σ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : (0 : ℝ) ^ (1 / 2 - ε - σ) = 0 := Real.zero_rpow hpos2.ne'
      have h2 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [h0] at h2
    simpa using h'.const_mul C
  have hsum : Filter.Tendsto (fun y : ℝ => c * y ^ (1 - 2 * σ) + C * y ^ (1 / 2 - ε - σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ht1.add ht2
  have hev : ∀ᶠ y : ℝ in nhdsWithin 0 (Set.Ioi 0),
      1 ≤ c * y ^ (1 - 2 * σ) + C * y ^ (1 / 2 - ε - σ) := by
    have hI : Set.Ioc (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) :=
      Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
    exact Filter.mem_of_superset hI (fun y hy => hcombine y hy.1 hy.2)
  have hge : (1 : ℝ) ≤ 0 := ge_of_tendsto hsum hev
  norm_num at hge
