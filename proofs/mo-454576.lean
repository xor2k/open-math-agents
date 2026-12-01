import OMAStatements.S_mo_454576

open Finset

-- A fixed two-label collision count determines the size up to exchanging the labels.
private theorem size_eq_or_complement {m k j : ℕ} (hk : k ≤ m) (hj : j ≤ m)
    (h : k.choose 2 + (m - k).choose 2 = j.choose 2 + (m - j).choose 2) :
    k = j ∨ k = m - j := by
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [Nat.cast_add, Nat.cast_choose_two, Nat.cast_sub hk, Nat.cast_sub hj] at hq
  have hfactor : ((k : ℚ) - j) * ((k : ℚ) + j - m) = 0 := by
    linear_combination hq
  rcases mul_eq_zero.mp hfactor with heq | heq
  · left
    exact_mod_cast sub_eq_zero.mp heq
  · right
    have hsum : (k : ℚ) + j = m := sub_eq_zero.mp heq
    have hsum' : k + j = m := by exact_mod_cast hsum
    omega

private theorem collision_fiber_bound (m c N : ℕ) :
    (univ.filter (fun s : Finset (Fin m) =>
      c + s.card.choose 2 + (m - s.card).choose 2 = N)).card ≤ 2 * m.choose (m / 2) := by
  let fiber := univ.filter (fun s : Finset (Fin m) =>
    c + s.card.choose 2 + (m - s.card).choose 2 = N)
  change fiber.card ≤ _
  obtain hempty | ⟨t, ht⟩ := fiber.eq_empty_or_nonempty
  · simp [hempty]
  have size_le (s : Finset (Fin m)) : s.card ≤ m := by
    simpa using card_le_card (subset_univ s)
  have htcount := (mem_filter.mp ht).2
  calc
    fiber.card ≤
        (((univ : Finset (Fin m)).powersetCard t.card) ∪
          univ.powersetCard (m - t.card)).card := by
      apply card_le_card
      intro s hs
      have hscount := (mem_filter.mp hs).2
      have heq : s.card.choose 2 + (m - s.card).choose 2 =
          t.card.choose 2 + (m - t.card).choose 2 := by omega
      simpa only [mem_union, mem_powersetCard, subset_univ, true_and] using
        size_eq_or_complement (size_le s) (size_le t) heq
    _ ≤ ((univ : Finset (Fin m)).powersetCard t.card).card +
        ((univ : Finset (Fin m)).powersetCard (m - t.card)).card := card_union_le _ _
    _ ≤ 2 * m.choose (m / 2) := by
      simpa only [card_powersetCard, card_univ, Fintype.card_fin, two_mul] using
        Nat.add_le_add (Nat.choose_le_middle t.card m) (Nat.choose_le_middle (m - t.card) m)

theorem OMA.solution : type_of% @OMA.S_mo_454576.main := by
  intro n L N
  rw [OMA.S_mo_454576.assignmentCount]
  refine sum_le_sum fun m _ => Nat.mul_le_mul_left _ ?_
  calc
    _ ≤ ∑ _w : Fin (n - m) → Fin L, 2 * m.choose (m / 2) :=
      sum_le_sum fun w _ => collision_fiber_bound m (OMA.S_mo_454576.otherPairs w) N
    _ = L ^ (n - m) * (2 * m.choose (m / 2)) := by simp
