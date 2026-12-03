import OMAStatements.S_arxiv_2104_11686
open OMA.S_arxiv_2104_11686
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686.main := by
  classical
  intro σ hnonneg hfinite p z hp hz
  let s := (hfinite z).toFinset
  have hs (j : ℕ) : j ∈ s ↔ σ j < z := (hfinite z).mem_toFinset
  let kernel (t : ℝ) := (z - t) ^ (p - 1)
  let piece (j : ℕ) := (Ioc (σ j) z).indicator kernel
  have hexp : -1 < p - 1 := by linarith
  have hkernel : IntegrableOn kernel (Ioc 0 z) volume := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mp
    have hpow : IntervalIntegrable (fun x : ℝ => x ^ (p - 1)) volume 0 z :=
      intervalIntegral.intervalIntegrable_rpow' hexp
    simpa [kernel] using hpow.symm.comp_sub_left z
  have hpiece (j : ℕ) : IntegrableOn (piece j) (Ioc 0 z) volume :=
    hkernel.indicator measurableSet_Ioc
  have hcount (t : ℝ) (ht : t ≤ z) :
      spectralCount σ t = ∑ j ∈ s, (if σ j < t then (1 : ℝ) else 0) := by
    unfold spectralCount
    apply tsum_eq_sum
    intro j hj
    have hjt : ¬ σ j < t := fun h => hj ((hs j).mpr (h.trans_le ht))
    simp [hjt]
  have hcongr :
      (∫ t in Ioc (0 : ℝ) z, kernel t * spectralCount σ t) =
        ∫ t in Ioc (0 : ℝ) z, ∑ j ∈ s, piece j t := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change kernel t * spectralCount σ t = ∑ j ∈ s, piece j t
    rw [hcount t ht.2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hjt : σ j < t
    · have hmem : t ∈ Ioc (σ j) z := ⟨hjt, ht.2⟩
      simp [piece, hjt, hmem]
    · have hmem : t ∉ Ioc (σ j) z := fun h => hjt h.1
      simp [piece, hjt, hmem]
  have hterm (j : ℕ) (hj : j ∈ s) :
      (∫ t in Ioc (0 : ℝ) z, piece j t) = (z - σ j) ^ p / p := by
    have haj : σ j ≤ z := ((hs j).mp hj).le
    change (∫ t, (Ioc (σ j) z).indicator kernel t ∂volume.restrict (Ioc 0 z)) = _
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left (hnonneg j))]
    rw [← intervalIntegral.integral_of_le haj]
    unfold kernel
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (p - 1)) z,
      sub_self, integral_rpow (Or.inl hexp)]
    simp [show p - 1 + 1 = p by ring, Real.zero_rpow hp.ne']
  have hsum : (∑' j, (max (z - σ j) 0) ^ p) =
      ∑ j ∈ s, (max (z - σ j) 0) ^ p := by
    apply tsum_eq_sum
    intro j hj
    have hzj : z ≤ σ j := le_of_not_gt (fun h => hj ((hs j).mpr h))
    rw [max_eq_right (sub_nonpos.mpr hzj), Real.zero_rpow hp.ne']
  change (∑' j, (max (z - σ j) 0) ^ p) =
    p * ∫ t in (0 : ℝ)..z, kernel t * spectralCount σ t
  rw [hsum, intervalIntegral.integral_of_le hz.le, hcongr,
    integral_finsetSum s (fun j _ => hpiece j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hterm j hj, max_eq_left (sub_nonneg.mpr ((hs j).mp hj).le)]
  field_simp
