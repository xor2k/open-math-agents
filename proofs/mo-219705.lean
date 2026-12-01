import OMAStatements.S_mo_219705

open MeasureTheory Set
open scoped BigOperators

private lemma ray_integral (M c : ℝ) (hM : 1 ≤ M) :
    IntegrableOn (fun t : ℝ => (if M ≤ t then c else 0) * t ^ (-2 : ℝ)) (Ici 1) ∧
      (∫ t : ℝ in Ici 1, (if M ≤ t then c else 0) * t ^ (-2 : ℝ)) = c * M⁻¹ := by
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have hfun : (fun t : ℝ => (if M ≤ t then c else 0) * t ^ (-2 : ℝ)) =
      (Ici M).indicator (fun t : ℝ => c * t ^ (-2 : ℝ)) := by
    funext t
    by_cases ht : M ≤ t <;> simp [ht]
  have hrestrict : (volume.restrict (Ici (1 : ℝ))).restrict (Ici M) =
      volume.restrict (Ici M) := by
    rw [Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (Ici_subset_Ici.mpr hM)]
  rw [hfun]
  constructor
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn, hrestrict]
    exact ((integrableOn_Ici_iff_integrableOn_Ioi (b := M)).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hpos)).const_mul c
  · rw [integral_indicator measurableSet_Ici, hrestrict, integral_const_mul,
      integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by norm_num) hpos]
    norm_num [Real.rpow_neg_one]

theorem OMA.solution : type_of% @OMA.S_mo_219705.main := by
  intro P hP
  have hM {S : Finset ℕ} (hS : S ∈ P.powerset) : 1 ≤ ((∏ p ∈ S, p : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Finset.one_le_prod' fun p hp =>
      (hP p (Finset.mem_powerset.mp hS hp)).one_le)
  rw [integral_finsetSum P.powerset (fun S hS => (ray_integral _ _ (hM hS)).1)]
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [(ray_integral _ _ (hM hS)).2, Finset.prod_neg, Finset.prod_inv_distrib, Nat.cast_prod]
