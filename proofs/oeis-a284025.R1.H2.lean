import OMAReductions.R_oeis_a284025_R1
import Mathlib

/-! The tip of Rule 782 along the positive x-axis.

Write `tip t d y` for the state of the cell `(t - d, y)` after `t` steps. Every cell outside the
diamond `|x| + |y| ≤ t` is off, and the cell `(t - d, y)` after `t + 1` steps depends only on cells
of depth at most `d` after `t` steps. Hence the depths `0 ≤ d ≤ 15` form a closed finite system
(496 cells in the box `0 ≤ d ≤ 15`, `|y| ≤ 15`). Simulating it from the single initial cell, its
state after 38 steps equals its state after 22 steps, so it has period 16 from step 22 on. The
statement then follows from a finite inspection of the axis cells at steps 22, ..., 37. -/

namespace A284025

open OMA.S_oeis_a284025 Finset

lemma cone (t : ℕ) (x y : ℤ) (h : (t : ℤ) < |x| + |y|) : cell 782 t x y = false := by
  induction t generalizing x y with
  | zero =>
    simp only [cell, decide_eq_false_iff_not]
    rintro ⟨rfl, rfl⟩
    simp at h
  | succ t ih =>
    have a1 := abs_add_le (x + 1) (-1)
    have a2 := abs_add_le (x - 1) 1
    have a3 := abs_add_le (y + 1) (-1)
    have a4 := abs_add_le (y - 1) 1
    simp only [abs_neg, abs_one, add_neg_cancel_right, sub_add_cancel] at a1 a2 a3 a4
    push_cast at h
    simp only [cell]
    rw [ih x y (by linarith), ih (x + 1) y (by linarith), ih (x - 1) y (by linarith),
      ih x (y + 1) (by linarith), ih x (y - 1) (by linarith)]
    decide

/-- State of the cell at depth `d` behind the tip `(t, 0)`. -/
def tip (t : ℕ) (d y : ℤ) : Bool := cell 782 t ((t : ℤ) - d) y

/-- One step of the tip system. -/
def stepFn (g : ℤ → ℤ → Bool) (d y : ℤ) : Bool :=
  if d < 0 ∨ d < y ∨ d < -y then false else
    (782 : ℕ).testBit ((g (d - 1) y).toNat + 2 * ((g (d - 2) y).toNat + (g d y).toNat +
      (g (d - 1) (y + 1)).toNat + (g (d - 1) (y - 1)).toNat))

lemma tip_succ (t : ℕ) (d y : ℤ) : tip (t + 1) d y = stepFn (tip t) d y := by
  unfold stepFn
  split_ifs with h
  · apply cone
    have := le_abs_self (((t + 1 : ℕ) : ℤ) - d)
    have := le_abs_self y
    have := neg_abs_le y
    push_cast at *
    omega
  · unfold tip
    rw [show ((t + 1 : ℕ) : ℤ) - d = (t : ℤ) - (d - 1) by push_cast; ring]
    simp only [cell]
    rw [show (t : ℤ) - (d - 1) + 1 = t - (d - 2) by ring,
      show (t : ℤ) - (d - 1) - 1 = t - d by ring]

lemma stepFn_congr (g g' : ℤ → ℤ → Bool) (h : ∀ d ≤ 15, ∀ y, g d y = g' d y) :
    ∀ d ≤ 15, ∀ y, stepFn g d y = stepFn g' d y := by
  intro d hd y
  unfold stepFn
  rw [h (d - 1) (by omega), h (d - 2) (by omega), h d hd, h (d - 1) (by omega),
    h (d - 1) (by omega)]

def tabulate (f : ℤ → ℤ → Bool) : List (List Bool) :=
  (List.range 16).map (fun i : ℕ => (List.range 31).map (fun j : ℕ => f (i : ℤ) ((j : ℤ) - 15)))

def get (A : List (List Bool)) (d y : ℤ) : Bool :=
  if 0 ≤ d ∧ d ≤ 15 ∧ -15 ≤ y ∧ y ≤ 15 then (A.getD d.toNat []).getD (y + 15).toNat false
  else false

lemma get_tabulate (f : ℤ → ℤ → Bool) (d y : ℤ) (h : 0 ≤ d ∧ d ≤ 15 ∧ -15 ≤ y ∧ y ≤ 15) :
    get (tabulate f) d y = f d y := by
  unfold get tabulate
  rw [if_pos h]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, d = i := ⟨d.toNat, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, y + 15 = j := ⟨(y + 15).toNat, by omega⟩
  have hy : y = (j : ℤ) - 15 := by omega
  rw [hj, hy]
  have hi : i < 16 := by omega
  have hj' : j < 31 := by omega
  simp only [Int.toNat_natCast, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj', Option.map_some, Option.getD_some]

def stepArr (A : List (List Bool)) : List (List Bool) := tabulate (stepFn (get A))

def A0 : List (List Bool) := tabulate (fun d y => decide (d = 0 ∧ y = 0))

def St (t : ℕ) : List (List Bool) := stepArr^[t] A0

lemma St_succ (t : ℕ) : St (t + 1) = stepArr (St t) := by
  simp only [St, Function.iterate_succ_apply']

lemma get_out (A : List (List Bool)) (d y : ℤ) (h : ¬ (0 ≤ d ∧ d ≤ 15 ∧ -15 ≤ y ∧ y ≤ 15)) :
    get A d y = false := by
  unfold get; rw [if_neg h]

lemma tip_eq (t : ℕ) : ∀ d ≤ 15, ∀ y, tip t d y = get (St t) d y := by
  induction t with
  | zero =>
    intro d hd y
    by_cases hb : 0 ≤ d ∧ d ≤ 15 ∧ -15 ≤ y ∧ y ≤ 15
    · rw [St, Function.iterate_zero_apply, A0, get_tabulate _ _ _ hb]
      simp only [tip, cell, Nat.cast_zero, zero_sub, neg_eq_zero]
    · rw [get_out _ _ _ hb]
      apply cone
      have := le_abs_self (((0 : ℕ) : ℤ) - d)
      have := le_abs_self y
      have := neg_abs_le y
      have := abs_nonneg (((0 : ℕ) : ℤ) - d)
      omega
  | succ t ih =>
    intro d hd y
    rw [tip_succ, stepFn_congr _ _ ih d hd y, St_succ]
    by_cases hb : 0 ≤ d ∧ d ≤ 15 ∧ -15 ≤ y ∧ y ≤ 15
    · rw [stepArr, get_tabulate _ _ _ hb]
    · rw [get_out _ _ _ hb]
      unfold stepFn
      rw [if_pos (by omega)]

lemma period16 : St 38 = St 22 := by decide +kernel

lemma St_period (n : ℕ) (hn : 22 ≤ n) : St (n + 16) = St n := by
  induction n, hn using Nat.le_induction with
  | base => exact period16
  | succ t _ ih => rw [show t + 1 + 16 = (t + 16) + 1 by omega, St_succ, ih, ← St_succ]

lemma St_reduce (n : ℕ) (hn : 22 ≤ n) : St n = St (22 + (n - 22) % 16) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 38
    · congr 1; omega
    · have := St_period (n - 16) (by omega)
      rw [show n - 16 + 16 = n by omega] at this
      rw [this, ih (n - 16) (by omega) (by omega)]
      congr 2; omega

lemma check_zero : ∀ k < 16, get (St (22 + k)) 14 0 = false ∧ get (St (22 + k)) 15 0 = false := by
  decide +kernel

lemma check_tail : ∀ k < 16, ∀ d : ℕ, d < 14 →
    get (St (22 + (k + 8) % 16)) (d : ℤ) 0 = get (St (22 + k)) (d : ℤ) 0 := by
  decide +kernel

theorem h2 : OMA.R_oeis_a284025_R1.H2 := by
  unfold OMA.R_oeis_a284025_R1.H2
  refine ⟨fun n hn => ?_, ?_⟩
  · have e14 : ((n - 14 : ℕ) : ℤ) = (n : ℤ) - 14 := by omega
    have e15 : ((n - 15 : ℕ) : ℤ) = (n : ℤ) - 15 := by omega
    have t14 := tip_eq n 14 (by norm_num) 0
    have t15 := tip_eq n 15 (by norm_num) 0
    unfold tip at t14 t15
    rw [e14, e15, t14, t15, St_reduce n hn]
    exact check_zero _ (Nat.mod_lt _ (by norm_num))
  · intro tail n hn
    simp only [tail]
    apply sum_congr rfl
    intro d hd
    have hd' := mem_range.mp hd
    have e1 : ((n + 8 - d : ℕ) : ℤ) = ((n + 8 : ℕ) : ℤ) - (d : ℤ) := by omega
    have e2 : ((n - d : ℕ) : ℤ) = (n : ℤ) - (d : ℤ) := by omega
    have t1 := tip_eq (n + 8) d (by omega) 0
    have t2 := tip_eq n d (by omega) 0
    unfold tip at t1 t2
    rw [e1, e2, t1, t2, St_reduce (n + 8) (by omega), St_reduce n hn,
      show (n + 8 - 22) % 16 = ((n - 22) % 16 + 8) % 16 by omega,
      check_tail ((n - 22) % 16) (Nat.mod_lt _ (by norm_num)) d hd']

end A284025

theorem OMA.solution : OMA.R_oeis_a284025_R1.H2 := A284025.h2
