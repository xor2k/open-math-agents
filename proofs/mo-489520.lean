import OMAStatements.S_mo_489520

open OMA.S_mo_489520

theorem OMA.solution : type_of% @OMA.S_mo_489520.main := by
  constructor
  · intro F s z d h n
    induction n with
    | zero => simpa [orbit] using hasDerivAt_id' z
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_comm]
      exact (h n).comp z ih
  · classical
    let cutoff : Bool → Set ℂ := fun i =>
      if i then Metric.closedBall 0 1 else Metric.ball 0 1
    let F : Bool → ℂ → ℂ := fun i =>
      (cutoff i).piecewise (fun w => 2 * w) (fun _ => 0)
    have hsmall (i : Bool) : Metric.ball (0 : ℂ) 1 ⊆ cutoff i := by
      cases i
      · exact fun _ h => h
      · exact Metric.ball_subset_closedBall
    have hbound (i : Bool) : cutoff i ⊆ Metric.closedBall (0 : ℂ) 1 := by
      cases i
      · exact Metric.ball_subset_closedBall
      · exact fun _ h => h
    have hzero (i : Bool) : F i 0 = 0 := by
      simp [F, Set.piecewise]
    refine ⟨F, fun _ => 2, ?_, ?_, ?_⟩
    · intro heq
      have h := congrFun heq (1 : ℂ)
      norm_num [F, cutoff, Set.piecewise, Metric.mem_ball, Metric.mem_closedBall,
        dist_zero_right] at h
    · intro i
      have hmeas : MeasurableSet (cutoff i) := by
        cases i
        · exact Metric.isOpen_ball.measurableSet
        · exact Metric.isClosed_closedBall.measurableSet
      refine ⟨Measurable.piecewise hmeas (measurable_const.mul measurable_id) measurable_const,
        hzero i, ?_, RCLike.norm_two⟩
      apply (hasDerivAt_const_mul (x := (0 : ℂ)) 2).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
      exact Set.piecewise_eq_of_mem _ _ _ (hsmall i hw)
    · intro z s
      have hstay (N : ℕ) (hN : orbit F s z N = 0) : ∀ n ≥ N, orbit F s z n = 0 := by
        exact Nat.le_induction hN (fun n _ ih => by rw [orbit, ih, hzero])
      -- Until absorption, every iterate is the corresponding power of two times the start.
      have hpow (n : ℕ) : orbit F s z n = 0 ∨ orbit F s z n = (2 : ℂ) ^ n * z := by
        induction n with
        | zero => exact Or.inr (by simp [orbit])
        | succ n ih =>
          rw [orbit]
          rcases ih with h | h
          · exact Or.inl (by rw [h, hzero])
          · rw [h]
            by_cases hw : (2 : ℂ) ^ n * z ∈ cutoff (s n)
            · right
              simp [F, hw, pow_succ', mul_assoc]
            · left
              simp [F, hw]
      by_cases hz : z = 0
      · exact ⟨0, hstay 0 hz⟩
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖z‖) (one_lt_two (α := ℝ))
      have hout (i : Bool) : (2 : ℂ) ^ k * z ∉ cutoff i := by
        intro hi
        have hb : ‖(2 : ℂ) ^ k * z‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hbound i hi
        rw [norm_mul, norm_pow, RCLike.norm_two] at hb
        exact (not_lt_of_ge hb) ((div_lt_iff₀ hzpos).mp hk)
      refine ⟨k + 1, hstay _ ?_⟩
      rw [orbit]
      rcases hpow k with h | h
      · rw [h, hzero]
      · rw [h]
        simp [F, hout]
