import OMAStatements.S_mo_76761

open OMA.S_mo_76761

theorem OMA.solution : type_of% @OMA.S_mo_76761.main := by
  rintro ⟨steps, trace, hzero, hgrowth, houtput, C, hC, hbound⟩
  have hlength (n t : ℕ) : (trace n t).length ≤ t := by
    induction t with
    | zero => simp [hzero n]
    | succ t ih => exact (hgrowth n t).trans (Nat.add_le_add_right ih 1)
  have hlogs : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hevent : ∀ᶠ n : ℕ in Filter.atTop, C < Real.log (Real.log (n : ℝ)) :=
    hlogs.eventually (Filter.eventually_gt_atTop C)
  have hz : ∀ᶠ n : ℕ in Filter.atTop, 0 < n := Filter.eventually_gt_atTop 0
  obtain ⟨n, hb, hl, hpos⟩ := (hbound.and (hevent.and hz)).exists
  have hn : n ≤ steps n := by
    simpa only [(houtput n).1] using hlength n (steps n)
  have hn' : (n : ℝ) ≤ (steps n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
  have hlogpos := hC.trans hl
  have hmul : (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ C * (n : ℝ) := by
    calc
      _ ≤ (C * ((n : ℝ) / Real.log (Real.log (n : ℝ)))) *
          Real.log (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (hn'.trans hb) hlogpos.le
      _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ hlogpos.ne']
  rw [mul_comm C (n : ℝ)] at hmul
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hl hnpos)) hmul
