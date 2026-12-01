import OMAStatements.S_mo_258539
import Mathlib

open MeasureTheory
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_258539.main := by
  intro M _ μ K hK x n c hc V A hV hA
  have hnorm (z : M) : ‖K z‖ = ‖K x‖ := by
    obtain ⟨s, hs, heq⟩ := hK x z
    rw [heq, Lp.norm_compMeasurePreserving]
  have henergy (i : Fin n) :
      ⟪V i 0, V i 0⟫_ℝ = -⟪K x, A i⟫_ℝ := by
    have hconstant : (fun r => ⟪K (c i r), K (c i r)⟫_ℝ) = fun _ => ‖K x‖ ^ 2 := by
      funext r
      rw [real_inner_self_eq_norm_sq, hnorm]
    have horthogonal (t : ℝ) : ⟪K (c i t), V i t⟫_ℝ = 0 := by
      have hd := (hV i t).inner ℝ (hV i t)
      rw [hconstant] at hd
      have hz := hd.unique (hasDerivAt_const t (‖K x‖ ^ 2))
      rw [real_inner_comm (K (c i t)) (V i t)] at hz
      linarith
    have hd := (hV i 0).inner ℝ (hA i)
    rw [funext horthogonal, hc i] at hd
    exact eq_neg_of_add_eq_zero_right (hd.unique (hasDerivAt_const 0 (0 : ℝ)))
  have hsquare (i : Fin n) : Integrable (fun y => (V i 0 y)^2) μ := by
    simpa only [Real.inner_apply, pow_two] using L2.integrable_inner (𝕜 := ℝ) (V i 0) (V i 0)
  have hproduct (i : Fin n) : Integrable (fun y => K x y * A i y) μ := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) (K x) (A i)
  simp_rw [mul_neg, Finset.mul_sum, integral_neg]
  rw [integral_finsetSum _ (fun i _ => hsquare i), integral_finsetSum _ (fun i _ => hproduct i),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [L2.inner_def, Real.inner_apply, pow_two] using henergy i
