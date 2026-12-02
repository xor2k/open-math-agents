import OMAStatements.S_mo_293357
import Mathlib

open OMA.S_mo_293357

theorem OMA.solution : type_of% @OMA.S_mo_293357.main := by
  refine ⟨6, ?_⟩
  intro s s' hs _ _ hlt hno
  set x := Nat.sqrt (s+1) with hx
  set r := s + 1 - x ^ 2 with hr
  set t := Nat.sqrt r with ht
  have h1 : x ^ 2 ≤ s + 1 := Nat.sqrt_le' _
  have h2 : s + 1 < (x+1) ^ 2 := Nat.lt_succ_sqrt' _
  have h3 : t ^ 2 ≤ r := Nat.sqrt_le' _
  have e1 : (x+1)^2 = x^2+2*x+1 := by ring
  have h4 : r ≤ 2 * x := by omega
  have hu : IsSumTwoSq (x ^ 2 + (t+1) ^ 2) := ⟨x, t+1, rfl⟩
  have h5 : s < x ^ 2 + (t+1) ^ 2 := by
    have : r < (t+1)^2 := Nat.lt_succ_sqrt' _
    omega
  have h6 : s' ≤ x ^ 2 + (t+1) ^ 2 := by
    by_contra h
    exact hno _ h5 (by omega) hu
  have e2 : (t+1)^2 = t^2+2*t+1 := by ring
  have h7 : s' - s ≤ 2 * t + 2 := by omega
  have h8 : t ^ 4 ≤ 8 * s := by
    have : t ^ 4 ≤ r ^ 2 := by
      calc t ^ 4 = (t^2)^2 := by ring
        _ ≤ r ^ 2 := Nat.pow_le_pow_left h3 2
    have : r ^ 2 ≤ (2*x) ^ 2 := Nat.pow_le_pow_left h4 2
    nlinarith
  set w : ℝ := (s : ℝ) ^ ((1 : ℝ) / 4) with hw
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hw4 : w ^ 4 = s := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hw1 : 1 ≤ w := by
    by_contra h; push Not at h
    have : w ^ 4 < 1 := pow_lt_one₀ (by positivity) h (by norm_num)
    linarith
  have h9 : (t : ℝ) ≤ 2 * w := by
    have : ((t : ℝ)) ^ 4 ≤ (2 * w) ^ 4 := by
      have : ((t ^ 4 : ℕ) : ℝ) ≤ ((8 * s : ℕ) : ℝ) := by exact_mod_cast h8
      push_cast at this
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
  have h10 : ((s' - s : ℕ) : ℝ) ≤ 2 * t + 2 := by exact_mod_cast h7
  nlinarith
