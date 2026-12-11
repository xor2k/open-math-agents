import OMAStatements.S_mo_415175

open OMA.S_mo_415175 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_415175.main := by
  rintro ⟨θ, hθ, hθ0, hb⟩
  have hcont : Continuous density := by unfold density; fun_prop
  have hc : 0 < |Φ 1 - Φ 2| := by
    apply abs_pos.mpr
    unfold Φ
    have h1 : (∫ u in (0:ℝ)..1, density u) - ∫ u in (0:ℝ)..2, density u
        = ∫ u in (2:ℝ)..1, density u :=
      intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)
    have hpos : 0 < ∫ u in (1:ℝ)..2, density u :=
      intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable _ _)
        (fun x => by unfold density; positivity) (by norm_num)
    have hneg : (∫ u in (2:ℝ)..1, density u) = -∫ u in (1:ℝ)..2, density u :=
      intervalIntegral.integral_symm _ _
    intro h
    linarith
  set c' : NNReal := ⟨|Φ 1 - Φ 2|, hc.le⟩ with hc'
  have hcc : (c' : ℝ) = |Φ 1 - Φ 2| := rfl
  have hc'pos : (0:NNReal) < c' := by
    rw [← NNReal.coe_lt_coe, hcc]; exact hc
  have ht : Tendsto (fun n : ℕ => θ ((n:NNReal)⁻¹)) atTop (𝓝 0) := by
    rw [← hθ0]
    exact (hθ.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
  obtain ⟨n, hn1, hn2⟩ :=
    ((ht.eventually (gt_mem_nhds hc'pos)).and (eventually_ge_atTop 1)).exists
  set s : NNReal := (n:NNReal)⁻¹ with hs
  have hspos : 0 < s := by
    rw [hs]; apply inv_pos.mpr; exact_mod_cast hn2
  have hsr : (0:ℝ) < (s:ℝ) := by exact_mod_cast hspos
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hsr
  have key := hb s hspos (Real.sqrt s - s)
  have e1 : (Real.sqrt s - s + s) / Real.sqrt s = 1 := by
    field_simp; ring
  have e2 : 2 * (Real.sqrt s - s + s) / Real.sqrt s = 2 := by
    field_simp; ring
  rw [e1, e2] at key
  have : (θ s : ℝ) < c' := by exact_mod_cast hn1
  rw [hcc] at this
  linarith
