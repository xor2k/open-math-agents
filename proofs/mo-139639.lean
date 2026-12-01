import OMAStatements.S_mo_139639

/-- adapted from `OAI.Nagata.FiniteExponents.mem_openIntegerInterval` in proofs/wp-nagata-s-conjecture-on-curves.R1.H3.R1.H2.lean -/
private theorem mem_rounded_interval {L U : ℝ} {x : ℤ} :
    x ∈ Finset.Icc (⌊L⌋ + 1) (⌈U⌉ - 1) ↔ L < (x : ℝ) ∧ (x : ℝ) < U := by
  rw [Finset.mem_Icc, Order.add_one_le_iff, Order.le_sub_one_iff, Int.floor_lt, Int.lt_ceil]

theorem OMA.solution : type_of% @OMA.S_mo_139639.main := by
  intro a c b₁ b₂ b₃ b₄ hac l u
  constructor
  · rintro ⟨x, y, hay, hya, hcy, hyc⟩
    -- The coordinates y - ax and y - cx put the two strips into an open rectangle.
    let r := (y : ℝ) - a * x
    let s := (y : ℝ) - c * x
    have hr : b₂ < r ∧ r < b₁ := by
      dsimp [r]
      constructor <;> linarith only [hya, hay]
    have hs : b₄ < s ∧ s < b₃ := by
      dsimp [s]
      constructor <;> linarith only [hyc, hcy]
    have hdiff : (x : ℝ) * (a - c) = s - r := by
      dsimp [r, s]
      ring
    have hleft : b₄ - b₁ < (x : ℝ) * (a - c) := by
      linarith only [hr.2, hs.1, hdiff]
    have hright : (x : ℝ) * (a - c) < b₃ - b₂ := by
      linarith only [hr.1, hs.2, hdiff]
    have hx : min l u < (x : ℝ) ∧ (x : ℝ) < max l u := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hac) with hneg | hpos
      · have hux : u < (x : ℝ) := (div_lt_iff_of_neg hneg).2 hright
        have hxl : (x : ℝ) < l := (lt_div_iff_of_neg hneg).2 hleft
        exact ⟨(min_le_right l u).trans_lt hux, hxl.trans_le (le_max_left l u)⟩
      · have hlx : l < (x : ℝ) := (div_lt_iff₀ hpos).2 hleft
        have hxu : (x : ℝ) < u := (lt_div_iff₀ hpos).2 hright
        exact ⟨(min_le_left l u).trans_lt hlx, hxu.trans_le (le_max_right l u)⟩
    refine ⟨x, mem_rounded_interval.mpr hx, ?_⟩
    -- The least integer above both lower lines is no greater than y.
    have hy : max (a * x + b₂) (c * x + b₄) < (y : ℝ) := max_lt hya hyc
    have hleast : ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 ≤ y :=
      Order.add_one_le_iff.mpr (Int.floor_lt.mpr hy)
    exact (Int.cast_le.mpr hleast).trans_lt (lt_min hay hcy)
  · rintro ⟨x, _, hx⟩
    refine ⟨x, ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1, ?_⟩
    have hlow : max (a * x + b₂) (c * x + b₄) <
        ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) := by
      simpa only [Int.cast_add, Int.cast_one] using
        Int.lt_floor_add_one (max (a * x + b₂) (c * x + b₄))
    obtain ⟨ha, hc⟩ := lt_min_iff.mp hx
    obtain ⟨ha', hc'⟩ := max_lt_iff.mp hlow
    exact ⟨ha, ha', hc, hc'⟩
