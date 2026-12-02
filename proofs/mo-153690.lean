import OMAStatements.S_mo_153690
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

open MeasureTheory
open OMA.S_mo_153690

private theorem raceMoment_eq {winning other s : ℝ} (h : 0 < winning + other + s) :
    raceMoment winning other s = winning / (winning + other + s) := by
  have exponent (t : ℝ) :
      -(winning * t) + -(other * t) + -(s * t) = -(winning + other + s) * t := by
    ring
  simp only [raceMoment, mul_assoc, ← Real.exp_add, exponent]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos h)]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, ← mul_div_assoc, mul_one]

private theorem jointMoment_formula (arrival detection s : ℝ) (ha : 0 ≤ arrival)
    (hd : 0 < detection) (hs : 0 ≤ s) (m k : ℕ) (hk : 0 < k) :
    jointMoment arrival detection s m k =
      (∏ i ∈ Finset.range m, arrival / (arrival + ((k + i : ℕ) : ℝ) * detection + s)) *
      (((k + m : ℕ) : ℝ) * detection /
        (arrival + ((k + m : ℕ) : ℝ) * detection + s)) := by
  have total_pos (j : ℕ) (hj : 0 < j) : 0 < arrival + (j : ℝ) * detection + s :=
    add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos ha (mul_pos (Nat.cast_pos.mpr hj) hd)) hs
  induction m generalizing k with
  | zero =>
    have h : 0 < (k : ℝ) * detection + arrival + s := by
      simpa only [add_comm ((k : ℝ) * detection) arrival] using total_pos k hk
    simp only [jointMoment, Finset.range_zero, Finset.prod_empty, one_mul, Nat.add_zero,
      raceMoment_eq h, add_comm ((k : ℝ) * detection) arrival]
  | succ m ih =>
    rw [jointMoment, raceMoment_eq (total_pos k hk), ih (k + 1) (Nat.succ_pos k),
      Finset.prod_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_153690.main := by
  intro arrival detection k ha hd hk
  refine ⟨fun s m hs => jointMoment_formula arrival detection s ha hd hs m k hk, ?_⟩
  let factor (i : ℕ) : ℝ := arrival / (arrival + ((k + i : ℕ) : ℝ) * detection)
  let survival (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, factor i
  have detection_pos (i : ℕ) : 0 < ((k + i : ℕ) : ℝ) * detection :=
    mul_pos (Nat.cast_pos.mpr (hk.trans_le (Nat.le_add_right k i))) hd
  have total_pos (i : ℕ) : 0 < arrival + ((k + i : ℕ) : ℝ) * detection :=
    add_pos_of_nonneg_of_pos ha (detection_pos i)

  -- Detection at step m is the difference of the two consecutive survival probabilities.
  have moment_sub (m : ℕ) :
      jointMoment arrival detection 0 m k = survival m - survival (m + 1) := by
    have detection_fraction :
        ((k + m : ℕ) : ℝ) * detection / (arrival + ((k + m : ℕ) : ℝ) * detection) =
          1 - factor m := by
      dsimp only [factor]
      rw [eq_sub_iff_add_eq, ← add_div, add_comm (((k + m : ℕ) : ℝ) * detection) arrival,
        div_self (total_pos m).ne']
    rw [jointMoment_formula arrival detection 0 ha hd le_rfl m k hk]
    simp only [add_zero]
    change survival m * _ = _
    rw [detection_fraction, mul_sub, mul_one,
      show survival (m + 1) = survival m * factor m from Finset.prod_range_succ _ _]
  have sum_eq (n : ℕ) :
      (∑ m ∈ Finset.range n, jointMoment arrival detection 0 m k) = 1 - survival n := by
    simp_rw [moment_sub]
    rw [Finset.sum_range_sub']
    simp [survival]

  have factor_nonneg (i : ℕ) : 0 ≤ factor i := div_nonneg ha (total_pos i).le
  have factor_lt_one : factor 0 < 1 :=
    (div_lt_one (total_pos 0)).2 (lt_add_of_pos_right _ (detection_pos 0))
  have factor_le (i : ℕ) : factor i ≤ factor 0 := by
    have cast_le : ((k + 0 : ℕ) : ℝ) ≤ ((k + i : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.add_le_add_left (Nat.zero_le i) k)
    exact div_le_div_of_nonneg_left ha (total_pos 0)
      (add_le_add_right (mul_le_mul_of_nonneg_right cast_le hd.le) arrival)
  have survival_zero : Filter.Tendsto survival Filter.atTop (nhds 0) := by
    refine squeeze_zero (g := fun n => factor 0 ^ n)
      (fun n => Finset.prod_nonneg (fun i _ => factor_nonneg i)) ?_ ?_
    · intro n
      simpa only [Finset.prod_const, Finset.card_range] using
        (Finset.prod_le_prod (s := Finset.range n) (g := fun _ => factor 0)
          (fun i _ => factor_nonneg i) (fun i _ => factor_le i))
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (factor_nonneg 0) factor_lt_one
  simp_rw [sum_eq]
  simpa only [sub_zero] using survival_zero.const_sub 1
