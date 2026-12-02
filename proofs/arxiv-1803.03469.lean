import OMAStatements.S_arxiv_1803_03469

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hmono hbounds
  by_cases hzero : N = 0
  · subst N
    simp
  have hN : 1 ≤ N := by omega
  have hinterval : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hinterval]
  let largeGaps := (Finset.Ico 1 N).filter (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|)
  change largeGaps.card ≤ ⌊Real.sqrt N⌋₊
  have hnonneg (k : ℕ) (hk : k ∈ Finset.Ico 1 N) : 0 ≤ q (k + 1) - q k := by
    obtain ⟨hk₁, hkN⟩ := Finset.mem_Ico.mp hk
    exact sub_nonneg.mpr (hmono k (k + 1) hk₁ (by omega) (by omega))
  have htotal :
      (∑ k ∈ Finset.Ico 1 N, (q (k + 1) - q k)) ≤ 1 := by
    -- adapted from `reciprocal_log_sum_lower` in proofs/Erdos321.erdos_321.variants.isTheta.lean
    rw [Finset.sum_Ico_sub q hN]
    exact (sub_le_self _ (hbounds 1 le_rfl hN).1).trans (hbounds N hN le_rfl).2
  have hcount : (largeGaps.card : ℝ) / Real.sqrt N ≤ 1 := by
    calc
      (largeGaps.card : ℝ) / Real.sqrt N = ∑ _k ∈ largeGaps, (1 / Real.sqrt N) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ k ∈ largeGaps, (q (k + 1) - q k) := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hkI, hkGap⟩ := Finset.mem_filter.mp hk
        simpa only [abs_of_nonneg (hnonneg k hkI)] using hkGap.le
      _ ≤ ∑ k ∈ Finset.Ico 1 N, (q (k + 1) - q k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k hk _ => hnonneg k hk)
      _ ≤ 1 := htotal
  have hsqrt : 0 < Real.sqrt N := by
    apply Real.sqrt_pos.2
    exact_mod_cast (show 0 < N by omega)
  apply Nat.le_floor
  simpa only [one_mul] using (div_le_iff₀ hsqrt).mp hcount
