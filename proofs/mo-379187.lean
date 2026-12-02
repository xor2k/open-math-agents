import OMAStatements.S_mo_379187

open MeasureTheory Set OMA.S_mo_379187

theorem OMA.solution : type_of% @OMA.S_mo_379187.main := by
  classical
  let g : ℝ → ℝ × ℝ := (Ioi (1 : ℝ)).indicator (fun _ => (1, 0))
  refine ⟨g, (memLp_top_const ((1, 0) : ℝ × ℝ)).indicator measurableSet_Ioi, ?_, ?_⟩
  · intro t ht
    exact indicator_of_notMem (not_lt_of_ge ht.2) _
  · rintro ⟨u, hu, htrace⟩
    have hcont : ContinuousOn (fun t => (u t).1) (Ioo (0 : ℝ) 2) :=
      continuous_fst.comp_continuousOn hu
    have hfst : (fun t => (u t).1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)]
        (fun t => (g t).1) := by
      filter_upwards [htrace] with t ht
      simpa [trace, representative] using congrArg Prod.fst ht
    have extend {a b c : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioo (0 : ℝ) 2)
        (hc : ∀ t ∈ Ioo a b, (g t).1 = c) :
        EqOn (fun t => (u t).1) (fun _ => c) (Ioo (0 : ℝ) 2 ∩ Icc a b) := by
      have hae : (fun t => (u t).1) =ᵐ[volume.restrict (Ioo a b)] (fun _ => c) :=
        Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub hfst)
          (ae_restrict_of_forall_mem measurableSet_Ioo hc)
      have heq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hcont.mono hsub) continuousOn_const
      refine heq.of_subset_closure (hcont.mono inter_subset_left) continuousOn_const
        (subset_inter hsub Ioo_subset_Icc_self) ?_
      rw [closure_Ioo hab.ne]
      exact inter_subset_right
    have hleft := extend (a := 0) (b := 1) (c := 0) (by norm_num)
      (Ioo_subset_Ioo le_rfl (by norm_num)) (fun t ht => by
        have hnot : t ∉ Ioi (1 : ℝ) := not_lt_of_ge ht.2.le
        simp [g, hnot])
    have hright := extend (a := 1) (b := 2) (c := 1) (by norm_num)
      (Ioo_subset_Ioo (by norm_num) le_rfl) (fun t ht => by
        have hmem : t ∈ Ioi (1 : ℝ) := ht.1
        simp [g, hmem])
    have hzero : (u 1).1 = 0 := hleft (x := 1) (by norm_num)
    have hone : (u 1).1 = 1 := hright (x := 1) (by norm_num)
    exact zero_ne_one (hzero.symm.trans hone)
