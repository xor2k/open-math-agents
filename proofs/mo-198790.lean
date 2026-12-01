import OMAStatements.S_mo_198790

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

open OMA.S_mo_198790

private theorem uniformCoordinate_eq_zero : uniformCoordinate = 0 := by
  exact uniformOn_eq_zero.mpr (.inl (Icc_infinite (neg_lt_self (by positivity))))

private theorem cubeLaw_one_eq_zero {n : ℕ} (hn : 0 < n) : cubeLaw 1 n = 0 := by
  -- As in mo-362279, compute the total mass using the product formula.
  rw [← Measure.measure_univ_eq_zero, cubeLaw, uniformCoordinate_eq_zero, Measure.pi_univ]
  let i : Fin 1 × Fin n := (0, ⟨0, hn⟩)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198790.main) := by
  intro h
  let f : BoundedContinuousFunction (Fin 1 → ℝ) ℝ := 1
  have hzero : (fun n => ∫ x, f (blockSums 1 n x) ∂cubeLaw 1 n) =ᶠ[atTop]
      (fun _ => 0) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [cubeLaw_one_eq_zero hn]
  have : IsProbabilityMeasure (gaussianVector 1) := by
    unfold gaussianVector
    infer_instance
  have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := by
    simpa [f] using (h.2 1 f).congr' hzero
  exact zero_ne_one (tendsto_const_nhds_iff.mp hlim)
