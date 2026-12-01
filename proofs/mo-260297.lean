import OMAStatements.S_mo_260297

open Set Filter MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_260297.main := by
  constructor
  · intro X _ _ _ α K C m r U hr hdiam hcover hcost
    refine (hausdorffMeasure_le_liminf_sum (α : ℝ) K r hr U
      (Eventually.of_forall hdiam) (Eventually.of_forall hcover)).trans ?_
    apply liminf_le_of_frequently_le'
    apply Frequently.of_forall
    intro n
    calc
      ∑ i : Fin (m n), Metric.ediam (U n i) ^ (α : ℝ) ≤
          ∑ _i : Fin (m n), r n ^ (α : ℝ) :=
        Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hdiam n i) α.coe_nonneg
      _ = (m n : ℝ≥0∞) * r n ^ (α : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ C := hcost n
  · let height (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
    have hlim : Tendsto height atTop (𝓝 0) := by
      simpa only [height, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hinj : Function.Injective height := by
      intro n m h
      have heq : (n : ℝ) = (m : ℝ) := add_right_cancel (inv_injective h)
      exact_mod_cast heq
    let S : Set ℝ := insert 0 (range height)
    let : Countable S := (countable_range height).insert 0
    let : Infinite S := Infinite.of_injective
      (fun n => ⟨height n, mem_insert_of_mem _ (mem_range_self n)⟩)
      (fun _ _ h => hinj (congrArg Subtype.val h))
    let I : Set ℝ := Icc 0 1
    let K : Set (ℝ × ℝ) := I ×ˢ S
    let slice (y : S) : Set (ℝ × ℝ) := I ×ˢ {(y : ℝ)}
    have hK : K = ⋃ y : S, slice y := by
      simp only [K, slice, ← prod_iUnion, iUnion_of_singleton_coe]
    have hmeasure (y : S) : hausdorffMeasure 1 (slice y) = 1 := by
      have hisom : Isometry (fun x : ℝ => (x, (y : ℝ))) := by
        intro x z
        simp [Prod.edist_eq]
      change hausdorffMeasure 1 (I ×ˢ {(y : ℝ)}) = 1
      rw [prod_singleton, hisom.hausdorffMeasure_image (Or.inl zero_le_one),
        hausdorffMeasure_real]
      simp [I, Real.volume_Icc]
    have hdim (y : S) : dimH (slice y) = 1 := by
      have h : hausdorffMeasure ((1 : ℝ≥0) : ℝ) (slice y) = 1 := hmeasure y
      simpa only [ENNReal.coe_one] using
        (dimH_of_hausdorffMeasure_ne_zero_ne_top (s := slice y) (d := 1)
          (by rw [h]; exact one_ne_zero) (by rw [h]; exact ENNReal.one_ne_top))
    have hdisj : Pairwise (Function.onFun Disjoint slice) := by
      intro y z hyz
      exact disjoint_prod.2 (Or.inr (disjoint_singleton.2 (Subtype.val_injective.ne hyz)))
    have htop : hausdorffMeasure 1 K = ⊤ := by
      rw [hK, measure_iUnion hdisj
        (fun y => measurableSet_Icc.prod (measurableSet_singleton (y : ℝ)))]
      simp_rw [hmeasure]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    refine ⟨K, isCompact_Icc.prod hlim.isCompact_insert_range, ?_, htop⟩
    rw [hK, dimH_iUnion, iSup_congr hdim]
    exact iSup_const
