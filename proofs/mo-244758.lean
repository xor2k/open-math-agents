import OMAStatements.S_mo_244758

open OMA.S_mo_244758

private theorem childPosition_sign (x : ℤ) (slot firstCoin secondCoin : Bool) :
    childPosition x slot firstCoin secondCoin ≠ 0 ∧
      decide (0 < childPosition x slot firstCoin secondCoin) = decide (0 < x) := by
  by_cases hx : 0 < x <;>
    cases slot <;> cases firstCoin <;> cases secondCoin <;>
    norm_num [childPosition, increment, sign, hx]

theorem OMA.solution : type_of% @OMA.S_mo_244758.main := by
  have hdesc (path : List (Bool × Bool × Bool)) (x : ℤ) (hx : x ≠ 0) :
      descendant x path ≠ 0 ∧ decide (0 < descendant x path) = decide (0 < x) := by
    induction path generalizing x with
    | nil => exact ⟨hx, rfl⟩
    | cons step rest ih =>
        obtain ⟨slot, firstCoin, secondCoin⟩ := step
        simp only [descendant]
        obtain ⟨hne, hsign⟩ := childPosition_sign x slot firstCoin secondCoin
        obtain ⟨hrest, hrestSign⟩ := ih _ hne
        exact ⟨hrest, hrestSign.trans hsign⟩
  -- Expand the sums over the two outcomes of each coin as in `proofs/mo-209478.lean`.
  have hproduct : pairMean (fun s b c => incr s b * incr s c) = 9 / 4 := by
    norm_num [pairMean, Fintype.sum_bool, incr, increment, sign]
  refine ⟨hdesc, ?_, ?_, ?_, ?_⟩
  · intro depth
    induction depth with
    | zero => rfl
    | succ depth ih =>
        simp only [slotPaths, List.length_append, List.length_map, ih, pow_succ, Nat.mul_two]
  · intro left right
    have hsign (path : List (Bool × Bool × Bool)) (s : Bool) :
        decide (0 < descendant (sign s) path) = s := by
      have hs : sign s ≠ 0 := by cases s <;> decide
      calc
        _ = decide (0 < sign s) := (hdesc path (sign s) hs).2
        _ = s := by cases s <;> decide
    simpa only [hsign] using hproduct
  · rw [hproduct]
    norm_num [pairMean, Fintype.sum_bool, incr, increment, sign]
  · refine ⟨?_, ?_, ?_⟩ <;> norm_num [pairMean, Fintype.sum_bool, sign]
