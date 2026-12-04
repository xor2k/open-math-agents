import OMAStatements.S_mo_38335
open OMA.S_mo_38335
open Filter Topology

def mo38335Trunc (u : Base) (s : Finset ℤ) : Base := by
  refine ⟨fun n => if n ∈ s then u n else 0, memℓp_gen ?_⟩
  exact summable_of_ne_finset_zero (s := s) (by
    intro n hn
    simp [hn])

lemma mo38335Norm (v : Base) : ‖v‖ ^ 2 = ∑' n : ℤ, ‖v n‖ ^ 2 := by
  simpa [Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v)

lemma mo38335TruncTendsto (u : Base) (hu : Summable (fun n : ℤ => ‖u n‖ ^ 2)) :
    Tendsto (mo38335Trunc u) atTop (𝓝 u) := by
  have he (s : Finset ℤ) :
      ‖mo38335Trunc u s - u‖ ^ 2 =
        (∑' n : ℤ, ‖u n‖ ^ 2) - ∑ n ∈ s, ‖u n‖ ^ 2 := by
    rw [mo38335Norm]
    let a : ℤ → ℝ := fun n => if n ∈ s then ‖u n‖ ^ 2 else 0
    have hz : ∀ n ∉ s, a n = 0 := by
      intro n hn
      simp [a, hn]
    have ha : Summable a := summable_of_ne_finset_zero hz
    have heq : (fun n : ℤ => ‖(mo38335Trunc u s - u) n‖ ^ 2) =
        (fun n : ℤ => ‖u n‖ ^ 2 - a n) := by
      funext n
      change ‖(if n ∈ s then u n else 0) - u n‖ ^ 2 = _
      by_cases hn : n ∈ s <;> simp [hn, a]
    rw [heq, hu.tsum_sub ha, tsum_eq_sum hz]
    congr 1
    exact Finset.sum_congr rfl (fun n hn => by simp [a, hn])
  have ht : Tendsto (fun s : Finset ℤ =>
      (∑' n : ℤ, ‖u n‖ ^ 2) - ∑ n ∈ s, ‖u n‖ ^ 2) atTop (𝓝 0) := by
    have hs : Tendsto (fun s : Finset ℤ => ∑ n ∈ s, ‖u n‖ ^ 2)
        atTop (𝓝 (∑' n : ℤ, ‖u n‖ ^ 2)) := hu.hasSum
    let t : ℝ := ∑' n : ℤ, ‖u n‖ ^ 2
    have ht' : Tendsto (fun s : Finset ℤ => t - ∑ n ∈ s, ‖u n‖ ^ 2)
        atTop (𝓝 (t - t)) := tendsto_const_nhds.sub hs
    rw [sub_self] at ht'
    exact ht'
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [(tendsto_order.1 ht).2 (ε ^ 2) (sq_pos_of_pos hε)] with s hs
  rw [dist_eq_norm]
  rw [← he s] at hs
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) hs

lemma mo38335ContinuousEval (n : ℤ) : Continuous (fun u : Base => u n) := by
  apply Metric.continuous_iff.2
  intro x ε hε
  refine ⟨ε, hε, ?_⟩
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  exact lt_of_le_of_lt (lp.norm_apply_le_norm (p := 2) (by norm_num) (y - x) n) hy

theorem OMA.solution : type_of% @OMA.S_mo_38335.main := by
  intro k hk f hf h u hu
  change Summable (energy k u) at hu
  change Summable (energy k (f u))
  have hnonneg (v : Base) (n : ℤ) : 0 ≤ energy k v n := by
    unfold energy
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  have hbound (A : Finset ℤ) : ∑ n ∈ A, energy k u n ≤ ∑' n, energy k u n :=
    hu.sum_le_tsum A (fun n _ => hnonneg u n)
  have hbase : Summable (fun n : ℤ => ‖u n‖ ^ 2) := by
    apply summable_of_sum_le (c := ∑' n, energy k u n) (fun n => sq_nonneg _)
    intro A
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hbound A)
    unfold energy
    have hw : 1 ≤ (1 + (n : ℝ) ^ 2) ^ k :=
      Real.one_le_rpow (by linarith [sq_nonneg (n : ℝ)]) hk.le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg ‖u n‖)
  obtain ⟨C, hC⟩ := h (∑' n, energy k u n)
  have htrunc (s : Finset ℤ) (A : Finset ℤ) :
      ∑ n ∈ A, energy k (f (mo38335Trunc u s)) n ≤ C := by
    apply hC (mo38335Trunc u s)
    · apply s.finite_toSet.subset
      intro n hn
      change (if n ∈ s then u n else 0) ≠ 0 at hn
      by_contra hns
      exact hn (if_neg hns)
    · intro B
      refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hbound B)
      unfold energy
      change (1 + (n : ℝ) ^ 2) ^ k * ‖(if n ∈ s then u n else 0)‖ ^ 2 ≤ _
      by_cases hn : n ∈ s
      · simp [hn]
      · simpa only [energy, if_neg hn, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
          using hnonneg u n
  apply summable_of_sum_le (c := C) (hnonneg (f u))
  intro A
  have hcont : Continuous (fun v : Base => ∑ n ∈ A, energy k v n) := by
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul ((mo38335ContinuousEval n).norm.pow 2)
  exact le_of_tendsto ((hcont.tendsto (f u)).comp
    ((hf.tendsto u).comp (mo38335TruncTendsto u hbase)))
    (Eventually.of_forall fun s => htrunc s A)
