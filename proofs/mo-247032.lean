import OMAStatements.S_mo_247032

open MeasureTheory OMA.S_mo_247032
open scoped ENNReal NNReal

private theorem bmo_one : bmo (fun _ : ℝ => 1) = 0 := by
  have hmean (a b : ℝ) (hab : a < b) : intervalMean (fun _ => 1) a b = 1 := by
    simp [intervalMean, intervalIntegral.integral_const, smul_eq_mul, (sub_pos.mpr hab).ne']
  apply le_antisymm _ zero_le
  unfold bmo
  apply iSup_le
  intro I
  rw [hmean _ _ I.property]
  simp [intervalMean]

private theorem bmo_pos_of_endpoints {f : ℝ → ℝ} (hf : Continuous f)
    (hne : f 0 ≠ f 1) : 0 < bmo f := by
  let m := intervalMean f 0 1
  have hosc : 0 < ∫ x in (0 : ℝ)..1, |f x - m| := by
    refine intervalIntegral.integral_pos zero_lt_one
      ((hf.sub continuous_const).abs.continuousOn) (fun x _ => abs_nonneg _) ?_
    by_cases h : f 0 = m
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, abs_pos.mpr (sub_ne_zero.mpr ?_)⟩
      exact fun he => hne (h.trans he.symm)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, abs_pos.mpr (sub_ne_zero.mpr h)⟩
  have hterm : 0 < ENNReal.ofReal (intervalMean (fun x => |f x - m|) 0 1) := by
    apply ENNReal.ofReal_pos.mpr
    simpa [intervalMean] using hosc
  apply hterm.trans_le
  unfold bmo
  let I : {I : ℝ × ℝ // I.1 < I.2} := ⟨(0, 1), zero_lt_one⟩
  exact le_iSup (fun J : {J : ℝ × ℝ // J.1 < J.2} =>
    ENNReal.ofReal
      (intervalMean (fun x => |f x - intervalMean f J.1.1 J.1.2|) J.1.1 J.1.2)) I

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247032.main) := by
  let f : ℝ → ℝ := fun x => min (max x 0) 1
  have hLip : LipschitzWith 1 f := (LipschitzWith.id.max_const 0).min_const 1
  have hbound : BddAbove (Set.range fun x => |f x|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    change |min (max x 0) 1| ≤ 1
    rw [abs_of_nonneg (le_min (le_max_right x 0) zero_le_one)]
    exact min_le_right _ _
  have hpos : 0 < bmo f := bmo_pos_of_endpoints hLip.continuous (by norm_num [f])
  have impossible (C : ℝ≥0)
      (hC : ∀ g : ℝ → ℝ, LocallyIntegrable g volume → bmo g ≠ ⊤ →
        bmo (fun x => g x * f x) ≤ (C : ℝ≥0∞) * bmo g) : False := by
    have h := hC (fun _ => 1) (locallyIntegrable_const 1) (by simp [bmo_one])
    exact (not_le_of_gt hpos) (by simpa [bmo_one] using h)
  rintro (hc | hl)
  · obtain ⟨C, hC⟩ := hc f hLip.continuous hbound
    exact impossible C hC
  · obtain ⟨C, hC⟩ := hl f hLip hbound
    exact impossible C hC
