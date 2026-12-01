import OMAStatements.S_mo_220857

open scoped NNReal
open OMA.S_mo_220857

-- adapted from `packing` in proofs/mo-370736.lean
private theorem closedBall_disjoint_iff {n : ℕ} (x y : Euclidean n) (r : ℝ≥0) :
    Disjoint (Metric.closedBall x r) (Metric.closedBall y r) ↔ 2 * (r : ℝ) < dist x y := by
  constructor
  · intro h
    by_contra! hd
    refine (Set.disjoint_left.mp h) (a := midpoint ℝ x y) ?_ ?_
    · rw [Metric.mem_closedBall, dist_midpoint_left, Real.norm_two]
      linarith
    · rw [Metric.mem_closedBall, dist_midpoint_right, Real.norm_two]
      linarith
  · intro h
    exact Metric.closedBall_disjoint_closedBall (by simpa only [two_mul] using h)

theorem OMA.solution : type_of% @OMA.S_mo_220857.main := by
  intro n N K center p r R
  have hpair (i j : Fin N) (hij : i ≠ j) :
      Disjoint (Metric.closedBall (center i) r) (Metric.closedBall (center j) r) ↔
        ¬ (conflictGraph center r).Adj i j := by
    rw [closedBall_disjoint_iff]
    change 2 * (r : ℝ) < dist (center i) (center j) ↔
      ¬ (i ≠ j ∧ dist (center i) (center j) ≤ 2 * (r : ℝ))
    simp [hij]
  constructor
  · rintro ⟨T, hcard, hdisj, hsup⟩
    refine ⟨T, hcard.ge, ?_, ?_⟩
    · intro i hi j hj hij
      exact (hpair i j hij).mp (hdisj hi hj hij)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sup_le_iff.mp hsup i hi⟩
  · rintro ⟨U, hcard, hind, hnear⟩
    obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨T, hTcard, ?_, Finset.sup_le_iff.mpr ?_⟩
    · intro i hi j hj hij
      exact (hpair i j hij).mpr (hind (hTU hi) (hTU hj) hij)
    · intro i hi
      exact (Finset.mem_filter.mp (hnear (hTU hi))).2
