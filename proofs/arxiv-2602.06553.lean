import OMAStatements.S_arxiv_2602_06553

open OMA.S_arxiv_2602_06553

private def exampleTerms : List Term :=
  [⟨.pureZ, zPower 3⟩, ⟨.pureBase, ⟨6, 0, 0, 0⟩⟩, ⟨.pureBase, ⟨0, 6, 0, 0⟩⟩,
    ⟨.oblique, ⟨1, 0, 0, 2⟩⟩]

private def trajectory : ℕ → State := next (initialState exampleTerms)

private theorem example_focused : Focused exampleTerms := by
  unfold Focused
  decide

private theorem before_monomial_phase (i : ℕ) (hi : i ≤ 4) :
    monomialPhase (trajectory i) = false := by
  interval_cases i <;> rfl

private theorem step_four_weight : weightedOrder (trajectory 4) = 0 := by
  change min (min ((2 : ℝ) / 3) ((↑(0 : ℕ) : ℝ) / 2)) (2 / 2) = 0
  norm_num [min_def]

-- Starting at step seven, the remaining terms are x²y³zⁿ⁺³ and z².
private def tailState (n b : ℕ) : State :=
  ⟨[⟨.pureZ, ⟨2, 3, 0, n + 3⟩⟩, ⟨.oblique, zPower 2⟩], zPower b⟩

private theorem tail_order (n b : ℕ) : order (tailState n b) = 2 := by
  simp [order, tailState, pureZ, zPower, Exp.mk.injEq]

private theorem tail_center (n b : ℕ) : center (tailState n b) = .z := by
  simp [center, tailState, pureMaximum, extract, setExponent, zPower, Exp.mk.injEq, base]

private theorem tail_step (n b : ℕ) :
    step (tailState n b) = tailState (n + n + 1) (b + 2) := by
  unfold step
  rw [tail_center, tail_order]
  have hz : n + 3 + (n + 3) - 2 = n + n + 1 + 3 := by omega
  simp [tailState, zPower, setExponent, extract, degree, hz]

private theorem trajectory_tail (k : ℕ) : ∃ n b, trajectory (7 + k) = tailState n b := by
  induction k with
  | zero => exact ⟨1, 2, rfl⟩
  | succ k ih =>
    obtain ⟨n, b, h⟩ := ih
    exact ⟨n + n + 1, b + 2, by
      change step (trajectory (7 + k)) = _
      rw [h, tail_step]⟩

private theorem tail_rank (n b : ℕ) :
    leadingRank (tailState n b) = (2 : ℝ) + 1 / 4 ∧ 0 < weightedOrder (tailState n b) := by
  have hphase : monomialPhase (tailState n b) = false := by
    simp [monomialPhase, tailState]
  constructor
  · simp [leadingRank, hphase, tail_order]
  · have hw : weightedOrder (tailState n b) = (5 : ℝ) / (↑(n + 3) : ℝ) := by
      unfold weightedOrder
      rw [tail_order]
      norm_num [tailState, zPower, Exp.mk.injEq, OMA.S_arxiv_2602_06553.residual,
        show n + 3 ≠ 0 by omega]
    rw [hw]
    positivity

private theorem step_five_rank :
    leadingRank (trajectory 5) = (2 : ℝ) + 1 / 4 ∧ 0 < weightedOrder (trajectory 5) := by
  refine ⟨rfl, ?_⟩
  change 0 < min ((2 : ℝ) / 3) ((↑(1 : ℕ) : ℝ) / 2)
  norm_num

private theorem step_six_rank :
    leadingRank (trajectory 6) = (2 : ℝ) + 1 / 4 ∧ 0 < weightedOrder (trajectory 6) := by
  refine ⟨rfl, ?_⟩
  change 0 < (3 : ℝ) / 3
  norm_num

private theorem later_rank (j : ℕ) (hj : 4 < j) :
    leadingRank (trajectory j) = (2 : ℝ) + 1 / 4 ∧ 0 < weightedOrder (trajectory j) := by
  rcases Nat.lt_or_ge j 7 with h | h
  · interval_cases j
    · exact step_five_rank
    · exact step_six_rank
  · obtain ⟨n, b, htail⟩ := trajectory_tail (j - 7)
    rw [Nat.add_sub_of_le h] at htail
    rw [htail]
    exact tail_rank n b

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2602_06553.main) := by
  rintro ⟨m, _, hm⟩
  obtain ⟨j, hj, _, himproves⟩ := hm exampleTerms example_focused 4 before_monomial_phase
  have hlt : RankLT (rank (trajectory j)) (rank (trajectory 4)) := himproves 4 le_rfl
  have hlead : leadingRank (trajectory 4) = (2 : ℝ) + 1 / 4 := rfl
  obtain ⟨hlater, hweight⟩ := later_rank j hj
  rcases hlt with h | ⟨_, h | ⟨h, _⟩⟩
  · exact (lt_irrefl _) (by simpa only [rank, hlead, hlater] using h)
  · exact (not_lt_of_ge hweight.le) (by simpa only [rank, step_four_weight] using h)
  · exact hweight.ne' (by simpa only [rank, step_four_weight] using h)
