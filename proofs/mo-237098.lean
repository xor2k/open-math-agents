import OMAStatements.S_mo_237098

open OMA.S_mo_237098

theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  have h1 : ∀ t : ℚ, (t ^ 2 - 1) ^ 2 + (2 * t) ^ 2 = (t ^ 2 + 1) ^ 2 := by
    intro t
    ring
  have h2 : ∀ n, 1 < ratio n := by
    intro n
    unfold ratio
    rw [one_lt_div (by positivity)]
    have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h3 : StrictMono ratio := by
    intro a b hab
    unfold ratio
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hab' : (a : ℚ) < (b : ℚ) := Nat.cast_lt.mpr hab
    have ha : (0 : ℚ) ≤ a := Nat.cast_nonneg a
    have hb : (0 : ℚ) ≤ b := Nat.cast_nonneg b
    have hsub : (0 : ℚ) < (b : ℚ) - a := sub_pos.mpr hab'
    have hpos : 0 < 2 * ((b : ℚ) - a) * (((a : ℚ) + 3) * ((b : ℚ) + 3) + 1) := by positivity
    linarith
  have h4 : (Set.range ratio).Infinite :=
    Set.infinite_range_of_injective h3.injective
  exact ⟨h1, h2, h3, h4⟩
