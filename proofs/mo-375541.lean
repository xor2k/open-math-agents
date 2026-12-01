import OMAStatements.S_mo_375541

open OMA.S_mo_375541

-- A left option gives the least nonnegative integer strictly above its value.
-- A right option gives the greatest nonpositive integer strictly below its value.
private theorem conwayLE_iff_value_le (g h : Game) :
    conwayLE g h ↔ value g ≤ value h := by
  cases g <;> cases h <;> simp only [conwayLE]
  case' zero.right b =>
    rw [conwayLE_iff_value_le b .zero]
  case' left.zero a =>
    rw [conwayLE_iff_value_le .zero a]
  case' left.left a b =>
    rw [conwayLE_iff_value_le (.left b) a]
  case' left.right a b =>
    rw [conwayLE_iff_value_le (.right b) a, conwayLE_iff_value_le b (.left a)]
  case' right.right a b =>
    rw [conwayLE_iff_value_le b (.right a)]
  all_goals
    simp only [value, true_iff]
    omega
termination_by sizeOf g + sizeOf h
decreasing_by all_goals (simp_wf <;> omega)

private theorem value_left_iterate (n : ℕ) :
    value (Game.left^[n] Game.zero) = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', value, ih, Nat.cast_succ]
    omega

private theorem value_right_iterate (n : ℕ) :
    value (Game.right^[n] Game.zero) = -(n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', value, ih, Nat.cast_succ]
    omega

private theorem value_canonical (z : ℤ) : value (canonical z) = z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact value_left_iterate (n + 1)
  | negSucc n =>
    simpa only [canonical, Int.negSucc_eq, Nat.cast_succ] using value_right_iterate (n + 1)

-- adapted from `reachB_spec` in proofs/CollatzConjecture.collatz_conjecture.R1.H2.R1.H1.lean
private theorem playsToOne_build (accelerated : Bool) (k n : ℕ)
    (reachesOne : (step accelerated)^[k] n = 1) :
    PlaysToOne accelerated n (build accelerated k n) := by
  induction k generalizing n with
  | zero =>
    have hn : n = 1 := by simpa only [Function.iterate_zero_apply] using reachesOne
    subst n
    exact PlaysToOne.stop
  | succ k ih =>
    by_cases hn : n = 1
    · subst n
      rw [build, if_pos (rfl : (1 : ℕ) = 1)]
      exact PlaysToOne.stop
    · rw [Function.iterate_succ_apply] at reachesOne
      have tail := ih (step accelerated n) reachesOne
      by_cases parity : n % 2 = 0
      · simpa only [build, if_neg hn, if_pos parity] using PlaysToOne.even hn parity tail
      · simpa only [build, if_neg hn, if_neg parity] using PlaysToOne.odd hn parity tail

theorem OMA.solution : type_of% @OMA.S_mo_375541.main := by
  exact ⟨conwayLE_iff_value_le, value_canonical, playsToOne_build⟩
