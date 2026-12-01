import OMAStatements.S_mo_206861

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_206861.main := by
  classical
  intro p hp _ n A hmeas hsubset hdisjoint
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans hp)
  let w : Fin (3 ^ n) → ℝ := fun k => (volume.real (A k)) ^ (1 / p)
  let T : (Fin (3 ^ n) → ℝ) →ₗ[ℝ] (Fin (3 ^ n) → ℝ) :=
    { toFun := fun c k => w k * c k
      map_add' := by
        intro c d
        ext k
        simp [mul_add]
      map_smul' := by
        intro r c
        ext k
        simp [smul_eq_mul, mul_left_comm] }
  refine ⟨T, ?_⟩
  intro c
  have hpoint : (fun x => |∑ k, c k * (A k).indicator (fun _ => (1 : ℝ)) x| ^ p) =
      fun x => ∑ k, (A k).indicator (fun _ => |c k| ^ p) x := by
    funext x
    by_cases hx : ∃ k, x ∈ A k
    · obtain ⟨k, hk⟩ := hx
      have hout (l : Fin (3 ^ n)) (hl : l ≠ k) : x ∉ A l :=
        fun hx' => Set.disjoint_left.mp (hdisjoint l k hl) hx' hk
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun l _ hl => by
        rw [Set.indicator_of_notMem (hout l hl), mul_zero])]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun l _ hl =>
        Set.indicator_of_notMem (hout l hl) _)]
      simp [Set.indicator_of_mem hk]
    · have hout (k : Fin (3 ^ n)) : x ∉ A k := fun hk => hx ⟨k, hk⟩
      simp [Set.indicator_of_notMem (hout _), Real.zero_rpow hp0]
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hrestrict (k : Fin (3 ^ n)) : μ.restrict (A k) = volume.restrict (A k) :=
    Measure.restrict_restrict_of_subset (hsubset k)
  have hint (k : Fin (3 ^ n)) :
      Integrable ((A k).indicator (fun _ => |c k| ^ p)) μ := by
    rw [integrable_indicator_iff (hmeas k), IntegrableOn, hrestrict k]
    exact integrableOn_const
      (measure_ne_top_of_subset (hsubset k) isCompact_Icc.measure_lt_top.ne)
  change (∫ x, |∑ k, c k * (A k).indicator (fun _ => (1 : ℝ)) x| ^ p ∂μ) = _
  rw [hpoint, integral_finsetSum _ (fun k _ => hint k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator (hmeas k), hrestrict k, setIntegral_const, smul_eq_mul]
  have hnonneg : 0 ≤ volume.real (A k) := ENNReal.toReal_nonneg
  change volume.real (A k) * |c k| ^ p = |w k * c k| ^ p
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hnonneg _), Real.mul_rpow
    (Real.rpow_nonneg hnonneg _) (abs_nonneg _)]
  rw [show (w k) ^ p = volume.real (A k) by
    dsimp [w]
    rw [← Real.rpow_mul hnonneg, one_div, inv_mul_cancel₀ hp0, Real.rpow_one]]
