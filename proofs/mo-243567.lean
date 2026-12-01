import OMAStatements.S_mo_243567

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_243567.main := by
  intro _ _ μ _ _ _ Q
  let B (R n : ℕ) : Set (ℕ → ℝ) := {y | ∑ i ∈ Finset.range n, (y i)^2 ≤ (R : ℝ)}
  have hB (R n : ℕ) : MeasurableSet (B R n) := by
    have hsum : Continuous (fun y : ℕ → ℝ => ∑ i ∈ Finset.range n, (y i)^2) := by
      fun_prop
    exact measurableSet_le hsum.measurable measurable_const
  have hset : {y : ℕ → ℝ | Summable (fun i : ℕ => (y i)^2)} = ⋃ R, ⋂ n, B R n := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, B]
    constructor
    · intro hy
      obtain ⟨R, hR⟩ := exists_nat_ge (∑' i : ℕ, (y i)^2)
      exact ⟨R, fun n => (hy.sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg (y i))).trans hR⟩
    · rintro ⟨R, hR⟩
      exact summable_of_sum_range_le (fun i => sq_nonneg (y i)) hR
  have hR : Monotone (fun R => ⋂ n, B R n) := by
    intro R S hRS
    refine Set.iInter_mono fun n y hy => ?_
    exact (show _ ≤ (R : ℝ) from hy).trans (Nat.cast_le.mpr hRS)
  have hn (R : ℕ) : Antitone (B R) := by
    intro m n hmn y hy
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      (fun i _ _ => sq_nonneg (y i))).trans hy
  have hmap (R n : ℕ) : (μ.map Q) (B R n) =
      μ {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)} :=
    Measure.map_apply Q.continuous.measurable (hB R n)
  have hInter (R : ℕ) : (μ.map Q) (⋂ n, B R n) = ⨅ n, (μ.map Q) (B R n) :=
    (hn R).measure_iInter (fun n => (hB R n).nullMeasurableSet)
      ⟨0, by rw [hmap]; exact measure_ne_top μ _⟩
  rw [hset, hR.measure_iUnion, iSup_congr hInter]
  simp only [hmap]
