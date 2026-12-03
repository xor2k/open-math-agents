import OMAStatements.S_mo_310304
import Mathlib

open OMA.S_mo_310304
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_310304.main := by
  intro Ω mΩ μ K f hf h0
  have hKnorm : ‖(K : ℝ)‖ = (K : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg K)]
  refine ⟨fun u hu => hf.comp_memLp h0 hu, ?_⟩
  intro u v
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
  apply ENNReal.ofReal_le_ofReal
  have hK : (K : ℝ) * dist u v = ‖(K : ℝ) • (u - v)‖ := by
    rw [dist_eq_norm, norm_smul, hKnorm]
  rw [hK, dist_eq_norm, Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_lt_top ((K : ℝ) • (u - v))).ne
  apply eLpNorm_mono_ae
  filter_upwards [Lp.coeFn_sub (hf.compLp h0 u) (hf.compLp h0 v),
    hf.coeFn_compLp h0 u, hf.coeFn_compLp h0 v,
    Lp.coeFn_smul (K : ℝ) (u - v), Lp.coeFn_sub u v] with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, hx4]
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [hx2, hx3, hx5]
  simp only [Function.comp_apply, Pi.sub_apply, norm_smul, hKnorm]
  simpa only [dist_eq_norm] using hf.dist_le_mul (u x) (v x)
