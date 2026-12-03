import OMAStatements.S_mo_479292

/-!
Christian Remling's counterexample in MathOverflow 479292 uses the Dirac measure at zero.
As in `proofs/mo-445399.lean`, integration against a Dirac measure evaluates the Fourier
character at the atom.
-/

open MeasureTheory Filter Topology
open OMA.S_mo_479292

private lemma dirPorous_singleton_zero {α : ℝ} (hα : 0 < α) :
    DirPorous α ({0} : Set UnitAddCircle) := by
  refine ⟨min (1 / 2) ((1 / 2 : ℝ) ^ α⁻¹),
    lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro θ hθ ε hε hsmall
  have hθ0 : θ = 0 := Set.mem_singleton_iff.mp hθ
  subst θ
  have hhalf : ε < 1 / 2 := hsmall.trans_le (min_le_left _ _)
  have hpow : ε ^ α < 1 / 2 := by
    calc
      ε ^ α < ((1 / 2 : ℝ) ^ α⁻¹) ^ α :=
        Real.rpow_lt_rpow hε.le (hsmall.trans_le (min_le_right _ _)) hα
      _ = 1 / 2 := Real.rpow_inv_rpow (by norm_num) hα.ne'
  refine ⟨ε, ε + 1 / 2, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [Set.disjoint_singleton_right]
    rintro ⟨t, ht, ht0⟩
    have ht_pos : 0 < t := hε.trans_le ht.1
    have ht_lt : t < 1 := ht.2.trans_lt (by linarith)
    exact ht_pos.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
      ⟨ht_pos.le, ht_lt⟩).mp ht0)
  · have hmem : (ε : UnitAddCircle) ∈ arc ε (ε + 1 / 2) :=
      ⟨ε, ⟨le_rfl, by linarith⟩, rfl⟩
    calc
      Metric.infDist (0 : UnitAddCircle) (arc ε (ε + 1 / 2)) ≤
          dist 0 (ε : UnitAddCircle) := Metric.infDist_le_dist_of_mem hmem
      _ ≤ ε := by
        rw [dist_zero_left]
        simpa only [Real.norm_eq_abs, abs_of_pos hε] using
          QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := ε)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479292.main) := by
  rintro ⟨α, hα, -, φ, -, hφ, hbound⟩
  obtain ⟨C, hC⟩ := hbound (Measure.dirac 0) inferInstance {0} isClosed_singleton
    (dirPorous_singleton_zero hα) (by simp)
  have hle : ∀ᶠ n in atTop, (1 : ℝ) ≤ C * φ n := by
    filter_upwards [hC] with n hn
    simpa only [integral_dirac, fourier_eval_zero, norm_one] using hn
  have hlim : Tendsto (fun n => C * φ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hφ
  exact (not_le_of_gt zero_lt_one) (ge_of_tendsto hlim hle)
