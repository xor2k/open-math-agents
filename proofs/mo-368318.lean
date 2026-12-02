import OMAStatements.S_mo_368318
import Mathlib

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.H368318
open Filter MeasureTheory
open scoped ENNReal Topology

lemma part1 {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ)
    (hw : AEStronglyMeasurable w μ) (hC : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (u v : ℕ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ)
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => ∫ x, v n x * w x * u n x ∂μ) atTop
        (𝓝 (∫ x, v₀ x * w x * u₀ x ∂μ)) := by
  obtain ⟨C, hC⟩ := hC
  let Wf : Lp ℝ ∞ μ := (memLp_top_of_bound hw C hC).toLp w
  have hWf : (Wf : X → ℝ) =ᵐ[μ] w := MemLp.coeFn_toLp _
  have key : ∀ f g : Lp ℝ 2 μ, ∫ x, f x * w x * g x ∂μ = @inner ℝ _ _ f (Wf • g : Lp ℝ 2 μ) := by
    intro f g
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hWf, Lp.coeFn_lpSMul (r := 2) Wf g] with x h1 h2
    rw [h2]; simp [h1]; ring
  simp_rw [key]
  have hWu : Tendsto (fun n => (Wf • u n : Lp ℝ 2 μ)) atTop (𝓝 (Wf • u₀ : Lp ℝ 2 μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => ‖Wf‖ * ‖u n - u₀‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul ‖Wf‖
      simpa using this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    have : (Wf • u n : Lp ℝ 2 μ) - Wf • u₀ = Wf • (u n - u₀) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, Lp.add_smul, Lp.smul_neg]
    rw [this]
    exact Lp.norm_smul_le _ _
  exact hv.inner hWu

noncomputable def g (y : ℝ) : ℝ := Real.exp (-y ^ 2)

lemma g_sq (y : ℝ) : g y ^ 2 = Real.exp (-2 * y ^ 2) := by
  rw [g, sq, ← Real.exp_add]; ring_nf

lemma deriv_g (y : ℝ) : deriv g y = -2 * y * Real.exp (-y ^ 2) := by
  unfold g
  rw [_root_.deriv_exp (by fun_prop)]
  simp; ring

lemma int1 : Integrable (fun y => g y ^ 2) := by
  simp_rw [g_sq]; exact integrable_exp_neg_mul_sq (by norm_num)

lemma int2 : Integrable (fun y => deriv g y ^ 2) := by
  have := (integrable_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num) (s := 2) (by norm_num)).const_mul 4
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only [deriv_g, Real.rpow_two]
  rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf

lemma int3 : Integrable (fun y => Real.exp (y - 2 * y ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq (b := 1) (by norm_num)).const_mul (Real.exp 1)).mono'
    (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y - 1)])

lemma e3 (y : ℝ) : Real.exp y * g y ^ 2 = Real.exp (y - 2 * y ^ 2) := by
  rw [g_sq, ← Real.exp_add]; ring_nf

end OMA.H368318

theorem OMA.solution : type_of% @OMA.S_mo_368318.main := by
  open OMA.H368318 in
  refine ⟨fun μ w hw hC u v u₀ v₀ hu hv => part1 μ w hw hC u v u₀ v₀ hu hv, ?_⟩
  let u : ℕ → ℝ → ℝ := fun n x => Real.exp (-(n : ℝ) / 2) * g (x - n)
  have hsq : ∀ n x, u n x ^ 2 = Real.exp (-(n : ℝ)) * g (x - n) ^ 2 := by
    intro n x
    simp only [u, mul_pow]
    congr 1
    rw [sq, ← Real.exp_add]; ring_nf
  have hd : ∀ n, deriv (u n) = fun x => Real.exp (-(n : ℝ) / 2) * deriv g (x - n) := by
    intro n; funext x
    simp only [u]
    rw [deriv_const_mul_field']
    simp only [deriv_comp_sub_const]
  have hdsq : ∀ n x, deriv (u n) x ^ 2 = Real.exp (-(n : ℝ)) * deriv g (x - n) ^ 2 := by
    intro n x
    rw [hd n, mul_pow]
    congr 1
    rw [sq, ← Real.exp_add]; ring_nf
  have he : ∀ n x, Real.exp x * u n x ^ 2 = Real.exp ((x - n) - 2 * (x - n) ^ 2) := by
    intro n x
    rw [hsq, ← e3, ← mul_assoc, ← Real.exp_add]; ring_nf
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; simp only [u, g]; fun_prop
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [hsq]; exact (int1.comp_sub_right _).const_mul _
    · simp_rw [hdsq]; exact (int2.comp_sub_right _).const_mul _
    · simp_rw [he]; exact int3.comp_sub_right _
  · simp_rw [hsq, integral_const_mul, integral_sub_right_eq_self (fun y => g y ^ 2)]
    simpa using hlim.mul_const (∫ y, g y ^ 2)
  · simp_rw [hdsq, integral_const_mul, integral_sub_right_eq_self (fun y => deriv g y ^ 2)]
    simpa using hlim.mul_const (∫ y, deriv g y ^ 2)
  · refine ⟨∫ y, Real.exp (y - 2 * y ^ 2), integral_exp_pos int3, fun n => ?_⟩
    simp_rw [he, integral_sub_right_eq_self (fun y => Real.exp (y - 2 * y ^ 2))]
    simp
