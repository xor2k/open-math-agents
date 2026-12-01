import OMAStatements.S_mo_311198

open OMA.S_mo_311198

theorem OMA.solution : type_of% @OMA.S_mo_311198.main := by
  classical
  intro d k M ε hε
  let δ := ENNReal.ofReal (2 * ε)
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (mul_pos two_pos hε)
  have hδ_top : δ ^ k ≠ ⊤ := (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  unfold coveringNumber
  refine le_iInf fun n => le_iInf fun ⟨p, hp⟩ => ?_
  change content k δ M / δ ^ k ≤ n
  apply (ENNReal.div_le_iff (pow_ne_zero k hδ_pos.ne') hδ_top).2
  let U (i : ℕ) := if hi : i < n then Metric.closedBall (p ⟨i, hi⟩) ε else ∅
  have hcover : M ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hp hx)
    exact Set.mem_iUnion.mpr ⟨i.val, by simpa [U, i.isLt] using hi⟩
  have hdiam (i : ℕ) : Metric.ediam (U i) ≤ δ := by
    by_cases hi : i < n
    · dsimp only [U]
      rw [dif_pos hi]
      apply Metric.ediam_le_of_forall_dist_le
      intro x hx y hy
      rw [Metric.mem_closedBall] at hx hy
      rw [two_mul]
      exact (dist_triangle_right x y (p ⟨i, hi⟩)).trans (add_le_add hx hy)
    · simp [U, hi]
  let w (i : ℕ) := if U i = ∅ then 0 else Metric.ediam (U i) ^ k
  calc
    content k δ M ≤ ∑' i, w i := by
      unfold content
      exact iInf_le_of_le U (iInf_le_of_le hcover (iInf_le _ hdiam))
    _ = ∑ i ∈ Finset.range n, w i :=
      tsum_eq_sum fun i hi => by
        have hni : ¬ i < n := fun h => hi (Finset.mem_range.mpr h)
        simp [w, U, hni]
    _ ≤ ∑ _i ∈ Finset.range n, δ ^ k := by
      apply Finset.sum_le_sum
      intro i _
      unfold w
      split_ifs
      · exact zero_le
      · exact pow_le_pow_left' (hdiam i) k
    _ = (n : ENNReal) * δ ^ k := by
      simp
