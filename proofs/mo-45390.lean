import OMAStatements.S_mo_45390

open Filter Asymptotics
open scoped Asymptotics BigOperators

namespace OMA.S_mo_45390

private theorem delayed_exp_add (c : ℝ) :
    delayed (fun x => Real.exp x + Real.exp (c * x)) =
      delayed Real.exp + delayed (fun x => Real.exp (c * x)) := by
  have hc : ContDiff ℝ ⊤ (fun x : ℝ => Real.exp (c * x)) := by
    fun_prop
  funext x
  simp only [delayed, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDeriv_fun_add Real.contDiff_exp.contDiffAt
    (hc.of_le le_top).contDiffAt, add_mul]

/-- For nonnegative arguments the delayed sum is bounded by the ordinary exponential series. -/
private theorem delayed_exp_bounds (c x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ delayed (fun y => Real.exp (c * y)) x ∧
      delayed (fun y => Real.exp (c * y)) x ≤ Real.exp (c * x) := by
  simp only [delayed, iteratedDeriv_exp_const_mul, mul_zero, Real.exp_zero, mul_one]
  have hterm (k : ℕ) (hk : k ∈ Finset.range ⌈x⌉₊) : 0 ≤ x - (k : ℝ) :=
    sub_nonneg.mpr (Nat.lt_ceil.mp (Finset.mem_range.mp hk)).le
  constructor
  · apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (pow_nonneg hc _) (div_nonneg (pow_nonneg (hterm k hk) _) (by positivity))
  · calc
      _ ≤ ∑ k ∈ Finset.range ⌈x⌉₊, (c * x) ^ k / (k.factorial : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [mul_pow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (hterm k hk) (sub_le_self _ (Nat.cast_nonneg _)) _)
            (by positivity))
          (pow_nonneg hc _)
      _ ≤ Real.exp (c * x) := Real.sum_le_exp_of_nonneg (mul_nonneg hc hx) _

-- adapted from `littleO` in Erdos160.erdos_160.better_lower.lean
private theorem exp_rate_littleO {r s : ℝ} (hrs : r < s) :
    (fun x : ℝ => Real.exp (r * x)) =o[atTop] (fun x => Real.exp (s * x)) := by
  rw [Real.isLittleO_exp_comp_exp_comp]
  refine (tendsto_id.const_mul_atTop (sub_pos.mpr hrs)).congr' ?_
  filter_upwards with x
  exact sub_mul s r x

end OMA.S_mo_45390

theorem OMA.solution : type_of% @OMA.S_mo_45390.main := by
  intro a b ha hb h c hc hcb
  dsimp only
  rw [OMA.S_mo_45390.delayed_exp_add]
  have hbound : OMA.S_mo_45390.delayed (fun x => Real.exp (c * x)) =O[atTop]
      (fun x => Real.exp (c * x)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    obtain ⟨hn, hle⟩ := OMA.S_mo_45390.delayed_exp_bounds c x hc.le hx
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg hn,
      abs_of_pos (Real.exp_pos _)] using hle
  have hsmall := (isLittleO_const_mul_right_iff ha.ne').mpr
    (hbound.trans_isLittleO (OMA.S_mo_45390.exp_rate_littleO ((lt_min_iff.mp hcb).1)))
  have hscaled : (fun x => a * Real.exp (c * (b * x))) =o[atTop]
      (fun x => a * Real.exp (b * x)) := by
    have hrate : c * b < b := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (lt_min_iff.mp hcb).2 hb
    simpa only [mul_assoc] using
      (isLittleO_const_mul_right_iff ha.ne').mpr
        ((OMA.S_mo_45390.exp_rate_littleO hrate).const_mul_left a)
  have hr := IsEquivalent.refl.add_isLittleO hscaled
  simpa only [Pi.add_def, mul_add] using (h.add_isLittleO hsmall).trans hr.symm
