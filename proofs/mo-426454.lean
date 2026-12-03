import OMAStatements.S_mo_426454
import Mathlib

namespace H426454
open OMA.S_mo_426454

lemma p1 (z : ℂ) (hz : z ≠ 0) : ∃ a b : ℝ,
        HasDerivAt (fun t : ℝ => u (z + t)) a 0 ∧
        HasDerivAt (fun t : ℝ => u (z + t * Complex.I)) b 0 ∧
        ((a : ℂ) - b * Complex.I) / 2 = z⁻¹ := by
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  refine ⟨2 * z.re / Complex.normSq z, 2 * z.im / Complex.normSq z, ?_, ?_, ?_⟩
  · have e : (fun t : ℝ => u (z + t)) = fun t => Real.log ((z.re + t) * (z.re + t) + z.im * z.im) := by
      funext t; simp [u, Complex.sq_norm, Complex.normSq_apply]
    rw [e]
    have h1 : HasDerivAt (fun t : ℝ => (z.re + t) * (z.re + t) + z.im * z.im)
        (1 * (z.re + 0) + (z.re + 0) * 1) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_add z.re)
      exact ((this.mul this).add_const _)
    have := h1.log (by simp; rw [Complex.normSq_apply] at hn; linarith)
    convert this using 1
    simp [Complex.normSq_apply]; ring
  · have e : (fun t : ℝ => u (z + t * Complex.I)) = fun t => Real.log (z.re * z.re + (z.im + t) * (z.im + t)) := by
      funext t; simp [u, Complex.sq_norm, Complex.normSq_apply]
    rw [e]
    have h1 : HasDerivAt (fun t : ℝ => z.re * z.re + (z.im + t) * (z.im + t))
        (1 * (z.im + 0) + (z.im + 0) * 1) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_add z.im)
      exact ((this.mul this).const_add _)
    have := h1.log (by simp; rw [Complex.normSq_apply] at hn; linarith)
    convert this using 1
    simp [Complex.normSq_apply]; ring
  · apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im] <;> field_simp

lemma p2 (r : ℝ) (hr : 0 < r) : ¬ MeasureTheory.MemLp (fun z : ℂ => z⁻¹) 2
          (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) r)) := by
  intro h
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm (by fun_prop)] at h
  have h' : MeasureTheory.IntegrableOn (fun z : ℂ => (fun y : ℝ => (y⁻¹) ^ 2) ‖z‖)
      (Metric.ball (0 : ℂ) r) MeasureTheory.volume := by
    show MeasureTheory.Integrable _ _
    simpa using h
  have h'' := (MeasureTheory.integrableOn_fun_norm_addHaar (E := ℂ) (μ := MeasureTheory.volume)
    (f := fun y : ℝ => (y⁻¹) ^ 2) (r := r)).mp h'
  simp only [Complex.finrank_real_complex] at h''
  have h3 : MeasureTheory.IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Set.Ioo 0 r) := by
    refine h''.congr_fun (fun y hy => ?_) measurableSet_Ioo
    have : 0 < y := hy.1
    simp [Real.rpow_neg_one]; field_simp
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hr] at h3
  norm_num at h3

end H426454

theorem OMA.solution : type_of% @OMA.S_mo_426454.main :=
  ⟨H426454.p1, H426454.p2⟩
