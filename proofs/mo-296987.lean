import OMAStatements.S_mo_296987
import Mathlib
namespace OMAH296987
open Real Filter Topology
noncomputable def F (z : ℝ) : ℝ := -(exp 1 ^ 2 / 2) * (2 * (z * log z)⁻¹ + (z * log z ^ 2)⁻¹)
lemma hd (z : ℝ) (hz : exp 1 ≤ z) : HasDerivAt F (z * OMA.S_mo_296987.ρ z) z := by
  have z0 : 0 < z := lt_of_lt_of_le (exp_pos 1) hz
  have l1 : 1 ≤ log z := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hz
  have l0 : log z ≠ 0 := by positivity
  have h := ((((hasDerivAt_id' z).mul (hasDerivAt_log z0.ne')).inv (mul_ne_zero z0.ne' l0)).const_mul 2).add
    (((hasDerivAt_id' z).mul ((hasDerivAt_log z0.ne').pow 2)).inv (mul_ne_zero z0.ne' (pow_ne_zero 2 l0)))
  have h2 := h.const_mul (-(exp 1 ^ 2 / 2))
  refine h2.congr_deriv ?_
  simp only [OMA.S_mo_296987.ρ, Pi.mul_apply, Pi.pow_apply]; field_simp; ring
lemma ht : Tendsto F atTop (𝓝 0) := by
  have a : Tendsto (fun z => z * log z) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop
  have b : Tendsto (fun z => z * log z ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ a
    filter_upwards [eventually_ge_atTop (exp 1)] with z hz
    have z0 : 0 < z := lt_of_lt_of_le (exp_pos 1) hz
    have l1 : 1 ≤ log z := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hz
    nlinarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) l1) z0.le]
  have := ((a.inv_tendsto_atTop.const_mul 2).add b.inv_tendsto_atTop).const_mul (-(exp 1 ^ 2 / 2))
  have e : F = fun z => -(exp 1 ^ 2 / 2) * (2 * (z * log z)⁻¹ + (z * log z ^ 2)⁻¹) := rfl
  rw [e]; simpa using this
lemma pos (z : ℝ) (hz : exp 1 < z) : 0 ≤ z * OMA.S_mo_296987.ρ z := by
  have z0 : 0 < z := lt_trans (exp_pos 1) hz
  have l1 : 1 ≤ log z := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hz.le
  unfold OMA.S_mo_296987.ρ; positivity
lemma part1 : (∫ z in Set.Ioi (Real.exp 1), z * OMA.S_mo_296987.ρ z) = 3 / 2 * Real.exp 1 := by
  have hi := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun x hx => hd x hx) pos ht
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx => hd x hx) hi ht]
  simp [F]; field_simp; rw [sq, ← exp_add]; norm_num
lemma part2 : ¬ MeasureTheory.IntegrableOn (fun z => z ^ 2 * OMA.S_mo_296987.ρ z) (Set.Ioi (Real.exp 1)) := by
  have A : ∀ᶠ x in atTop, HasDerivAt (fun x => Real.log (Real.log x)) ((Real.log x)⁻¹ * x⁻¹) x := by
    filter_upwards [Ioi_mem_atTop (exp 1)] with x hx
    have z0 : 0 < x := lt_trans (exp_pos 1) hx
    have l1 : 1 < log x := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) hx
    have := (hasDerivAt_log z0.ne').log (by linarith)
    convert this using 1; field_simp
  have B : Tendsto (fun x => ‖Real.log (Real.log x)‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  refine not_integrableOn_of_tendsto_norm_atTop_of_deriv_isBigO_filter atTop (Ioi_mem_atTop _)
    (A.mono (fun x hx ↦ hx.differentiableAt)) B ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [A, Ioi_mem_atTop (exp 1)] with x hx hx'
  rw [hx.deriv]
  have z0 : 0 < x := lt_trans (exp_pos 1) hx'
  have l1 : 1 < log x := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) hx'
  have e1 : 1 < exp 1 ^ 2 / 2 := by nlinarith [add_one_lt_exp (one_ne_zero)]
  have k : 0 < (log x)⁻¹ * x⁻¹ := by positivity
  rw [Real.norm_of_nonneg k.le, Real.norm_of_nonneg (by unfold OMA.S_mo_296987.ρ; positivity), one_mul]
  unfold OMA.S_mo_296987.ρ
  have : (log x)⁻¹ * x⁻¹ = x ^ 2 * ((2 * log x ^ 2) / (x ^ 3 * log x ^ 3)) / 2 := by
    field_simp
  rw [this]
  have h3 : 2 * log x ^ 2 / (x ^ 3 * log x ^ 3) ≤ (2 + 3 * log x + 2 * log x ^ 2) / (x ^ 3 * log x ^ 3) := by
    gcongr; nlinarith
  have h4 : 0 ≤ x ^ 2 * (2 * log x ^ 2 / (x ^ 3 * log x ^ 3)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg x)]
end OMAH296987

theorem OMA.solution : type_of% @OMA.S_mo_296987.main := ⟨OMAH296987.part1, OMAH296987.part2⟩
