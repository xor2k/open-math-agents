import OMAStatements.S_mo_426454
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Metric

private lemma log_normSq_partial_derivs (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun t : ℝ => OMA.S_mo_426454.u (z + t))
        (2 * z.re / Complex.normSq z) 0 ∧
    HasDerivAt (fun t : ℝ => OMA.S_mo_426454.u (z + t * Complex.I))
        (2 * z.im / Complex.normSq z) 0 := by
  have hsq : Complex.normSq z ≠ 0 := mt Complex.normSq_eq_zero.mp hz
  have hshift (x : ℝ) :
      HasDerivAt (fun t : ℝ => (x + t) ^ 2) (2 * x) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add x).fun_pow 2)
  have hx := (hshift z.re).add_const (z.im ^ 2)
  have hy := (hshift z.im).const_add (z.re ^ 2)
  have hx₀ : (z.re + 0) ^ 2 + z.im ^ 2 ≠ 0 := by
    simpa [Complex.normSq_apply, pow_two] using hsq
  have hy₀ : z.re ^ 2 + (z.im + 0) ^ 2 ≠ 0 := by
    simpa [Complex.normSq_apply, pow_two] using hsq
  constructor
  · simp only [OMA.S_mo_426454.u, Complex.sq_norm]
    simpa [Complex.normSq_apply, pow_two]
      using hx.log hx₀
  · simp only [OMA.S_mo_426454.u, Complex.sq_norm]
    simpa [Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, pow_two] using hy.log hy₀

theorem OMA.solution : type_of% @OMA.S_mo_426454.main := by
  constructor
  · intro z hz
    obtain ⟨hx, hy⟩ := log_normSq_partial_derivs z hz
    refine ⟨_, _, hx, hy, (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).2 ?_⟩
    apply Complex.ext <;>
      simp [Complex.inv_re, Complex.inv_im, Complex.mul_re, Complex.mul_im] <;> ring
  · intro r hr h
    have hsq : IntegrableOn (fun z : ℂ => (‖z‖⁻¹) ^ 2) (ball 0 r) := by
      unfold IntegrableOn
      simpa only [norm_inv] using (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    -- adapted from `rieszDiskIntegrable` in Erdos114.erdos_114.variants.large_n.R1.H2.lean
    have hrad := (integrableOn_fun_norm_addHaar (volume : Measure ℂ)
      (f := fun t : ℝ => (t⁻¹) ^ 2)).mp hsq
    have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo 0 r) := by
      refine hrad.congr_fun (fun t ht => ?_) measurableSet_Ioo
      simp [Complex.finrank_real_complex, smul_eq_mul, pow_two, ht.1.ne']
    have hinter := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mpr hinv
    simp [intervalIntegrable_inv_iff, hr.ne] at hinter
