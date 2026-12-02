import OMAStatements.S_mo_458433
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_mo_458433

private theorem hasSum_poissonMass_mul_pow (R T q : ℝ) :
    HasSum (fun n : ℕ => poissonMass R T n * q ^ n)
      (Real.exp (-(R * T)) * Real.exp (R * T * q)) := by
  have hseries := (NormedSpace.expSeries_div_hasSum_exp (R * T * q)).mul_left
    (Real.exp (-(R * T)))
  rw [← Real.exp_eq_exp_ℝ] at hseries
  have hterm (n : ℕ) : poissonMass R T n * q ^ n =
      Real.exp (-(R * T)) * ((R * T * q) ^ n / (n.factorial : ℝ)) := by
    rw [poissonMass, mul_pow (R * T) q]
    ring
  simpa only [hterm] using hseries

private theorem poisson_thinning (R rate T : ℝ) (hR : R ≠ 0) :
    (∑' n : ℕ, poissonMass R T n * (1 - rate / R) ^ n) = Real.exp (-(rate * T)) := by
  have harg : -(R * T) + R * T * (1 - rate / R) = -(rate * T) := by
    field_simp [hR]
    ring
  rw [(hasSum_poissonMass_mul_pow R T (1 - rate / R)).tsum_eq, ← Real.exp_add, harg]

private theorem tickMass_eq_zero_of_lt (pA pB : ℝ) (n : ℕ) (isA : Bool) (c : ℕ)
    (h : n < c) : tickMass pA pB n isA c = 0 := by
  induction n generalizing isA c with
  | zero => simp [tickMass, Nat.ne_of_gt h]
  | succ n ih =>
    cases c with
    | zero => omega
    | succ c =>
      simp [tickMass, ih isA (c + 1) (by omega), ih (!isA) c (by omega)]

private theorem tickMass_sum (pA pB : ℝ) (n : ℕ) (isA : Bool) :
    (∑ c ∈ Finset.range (n + 1), tickMass pA pB n isA c) = 1 := by
  induction n generalizing isA with
  | zero => simp [tickMass]
  | succ n ih =>
    have hfail : (∑ c ∈ Finset.range (n + 1), tickMass pA pB n isA (c + 1)) +
        tickMass pA pB n isA 0 = 1 := by
      rw [← Finset.sum_range_succ', Finset.sum_range_succ,
        tickMass_eq_zero_of_lt pA pB n isA (n + 1) (by omega), add_zero, ih]
    rw [Finset.sum_range_succ']
    simp only [tickMass, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    rw [add_right_comm, ← mul_add, hfail]
    ring

/-- Splitting at zero failures before the first completion gives the first-tick recursion. -/
private theorem runMass_succ_succ (pA pB : ℝ) (c f : ℕ) (isA : Bool) :
    runMass pA pB (c + 1) isA (f + 1) =
      (1 - chance pA pB isA) * runMass pA pB (c + 1) isA f +
        chance pA pB isA * runMass pA pB c (!isA) (f + 1) := by
  rw [runMass, Finset.sum_range_succ']
  simp only [pow_succ', Nat.add_sub_add_right, pow_zero, Nat.sub_zero, one_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [runMass]
  ring

private theorem tickMass_eq_runMass (pA pB : ℝ) (c f : ℕ) (isA : Bool) :
    tickMass pA pB (c + f) isA c = runMass pA pB c isA f := by
  induction c generalizing f isA with
  | zero =>
    rw [Nat.zero_add]
    induction f with
    | zero => simp [tickMass, runMass]
    | succ f ih =>
      rw [tickMass, ih, runMass, runMass, pow_succ']
  | succ c ihc =>
    induction f with
    | zero =>
      rw [Nat.add_zero, tickMass, tickMass_eq_zero_of_lt pA pB c isA (c + 1) (by omega)]
      simpa [runMass] using congrArg (chance pA pB isA * ·) (ihc 0 (!isA))
    | succ f ihf =>
      have hindex : c + 1 + f = c + (f + 1) := by omega
      rw [Nat.add_succ, tickMass, ihf, hindex, ihc, runMass_succ_succ]

private theorem tickMass_nonneg (pA pB : ℝ) (h : ∀ s, 0 ≤ chance pA pB s ∧ chance pA pB s ≤ 1)
    (n : ℕ) (isA : Bool) (c : ℕ) : 0 ≤ tickMass pA pB n isA c := by
  induction n generalizing isA c with
  | zero =>
    simp only [tickMass]
    split <;> norm_num
  | succ n ih =>
    have hf := sub_nonneg.mpr (h isA).2
    cases c with
    | zero => exact mul_nonneg hf (ih isA 0)
    | succ c =>
      exact add_nonneg (mul_nonneg hf (ih isA (c + 1)))
        (mul_nonneg (h isA).1 (ih (!isA) c))

private theorem tickMass_le_one (pA pB : ℝ) (h : ∀ s, 0 ≤ chance pA pB s ∧ chance pA pB s ≤ 1)
    (n : ℕ) (isA : Bool) (c : ℕ) : tickMass pA pB n isA c ≤ 1 := by
  by_cases hc : c ≤ n
  · rw [← tickMass_sum pA pB n isA]
    exact Finset.single_le_sum (fun j _ => tickMass_nonneg pA pB h n isA j)
      (Finset.mem_range.mpr (by omega))
  · rw [tickMass_eq_zero_of_lt pA pB n isA c (by omega)]
    exact zero_le_one

end OMA.S_mo_458433

open OMA.S_mo_458433

theorem OMA.solution : type_of% @OMA.S_mo_458433.main := by
  refine ⟨poisson_thinning, tickMass_sum, ?_⟩
  intro rateA rateB T a b ha hb hT
  dsimp only
  let R := rateA + rateB
  have hR : 0 < R := add_pos ha hb
  have hchance : ∀ s, 0 ≤ chance (rateA / R) (rateB / R) s ∧
      chance (rateA / R) (rateB / R) s ≤ 1 := by
    intro s
    cases s
    · exact ⟨div_nonneg hb.le hR.le, (div_le_one hR).mpr (le_add_of_nonneg_left ha.le)⟩
    · exact ⟨div_nonneg ha.le hR.le, (div_le_one hR).mpr (le_add_of_nonneg_right hb.le)⟩
  by_cases hab : a = b ∨ a = b + 1
  · simp only [jointTerm, if_pos hab]
    constructor
    · have hpoisson : Summable (poissonMass R T) := by
        simpa only [one_pow, mul_one] using (hasSum_poissonMass_mul_pow R T 1).summable
      have hmass (n : ℕ) : 0 ≤ poissonMass R T n := by
        unfold poissonMass
        positivity
      refine hpoisson.of_nonneg_of_le ?_ ?_
      · intro n
        rw [jointTerm, if_pos hab]
        exact mul_nonneg (hmass n) (tickMass_nonneg _ _ hchance n true (a + b))
      · intro n
        rw [jointTerm, if_pos hab]
        exact mul_le_of_le_one_right (hmass n) (tickMass_le_one _ _ hchance n true (a + b))
    · apply tsum_congr
      intro n
      by_cases hn : a + b ≤ n
      · rw [if_pos hn]
        congr 1
        simpa only [Nat.add_sub_of_le hn] using
          tickMass_eq_runMass (rateA / R) (rateB / R) (a + b) (n - (a + b)) true
      · rw [if_neg hn, tickMass_eq_zero_of_lt _ _ n true (a + b) (by omega), mul_zero]
  · have hzero : jointTerm rateA rateB T a b = 0 := by
      funext n
      simp [jointTerm, hab]
    rw [hzero, if_neg hab]
    exact ⟨summable_zero, tsum_zero⟩
