import OMAStatements.S_mo_375812
import Mathlib

namespace OMA.P_mo_375812

open Complex Set

private noncomputable def rightHalfPlaneMap (z : ℂ) : ℂ :=
  (Real.exp z.re : ℂ) + (z.im : ℂ) * I

private lemma rightHalfPlaneMap_re (z : ℂ) : (rightHalfPlaneMap z).re = Real.exp z.re := by
  simp only [rightHalfPlaneMap, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
    mul_zero, zero_mul, sub_zero, add_zero]

private lemma rightHalfPlaneMap_im (z : ℂ) : (rightHalfPlaneMap z).im = z.im := by
  simp [rightHalfPlaneMap, mul_im]

private lemma sq_mem_slitPlane_iff (w : ℂ) : w ^ 2 ∈ slitPlane ↔ w.re ≠ 0 := by
  rw [mem_slitPlane_iff, pow_two, mul_re, mul_im]
  constructor
  · rintro (h | h) hz
    · simp [hz] at h
      nlinarith [sq_nonneg w.im]
    · exact h (by simp [hz])
  · intro hr
    by_cases hi : w.im = 0
    · exact Or.inl (by simpa [hi] using mul_self_pos.mpr hr)
    · apply Or.inr
      rw [mul_comm w.im w.re, ← two_mul]
      exact mul_ne_zero two_ne_zero (mul_ne_zero hr hi)

private lemma dense_slitPlane : Dense slitPlane := by
  rw [Metric.dense_iff]
  intro z ε hε
  by_cases hz : z.im = 0
  · refine ⟨z + ((ε / 2 : ℝ) : ℂ) * I, ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I,
        mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · exact mem_slitPlane_iff.mpr (Or.inr (by simpa [mul_im, hz] using (half_pos hε).ne'))
  · exact ⟨z, Metric.mem_ball_self hε, mem_slitPlane_iff.mpr (Or.inr hz)⟩

end OMA.P_mo_375812

open Complex Set OMA.P_mo_375812 in
theorem OMA.solution : type_of% @OMA.S_mo_375812.main := by
  let f (z : ℂ) := rightHalfPlaneMap z ^ 2
  have hrange : range f = slitPlane := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact (sq_mem_slitPlane_iff _).mpr (by rw [rightHalfPlaneMap_re]; exact (Real.exp_pos _).ne')
    · intro hz
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z zero_lt_two
      have hne := (sq_mem_slitPlane_iff w).mp (hw.symm ▸ hz)
      have lift (v : ℂ) (hv : 0 < v.re) (hvz : v ^ 2 = z) : z ∈ range f := by
        refine ⟨⟨Real.log v.re, v.im⟩, ?_⟩
        have heq : rightHalfPlaneMap ⟨Real.log v.re, v.im⟩ = v := by
          apply Complex.ext
          · rw [rightHalfPlaneMap_re]
            exact Real.exp_log hv
          · rw [rightHalfPlaneMap_im]
        change rightHalfPlaneMap ⟨Real.log v.re, v.im⟩ ^ 2 = z
        rwa [heq]
      rcases lt_or_gt_of_ne hne with hn | hp
      · exact lift (-w) (by simpa using neg_pos.mpr hn) (by simpa using hw)
      · exact lift w hp hw
  have hdense : DenseRange f := by
    change Dense (range f)
    rw [hrange]
    exact dense_slitPlane
  refine ⟨f, ?_, ?_, hdense, hrange, ?_⟩
  · unfold f rightHalfPlaneMap
    fun_prop
  · intro x y h
    change rightHalfPlaneMap x ^ 2 = rightHalfPlaneMap y ^ 2 at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hxy | hxy
    · apply Complex.ext
      · exact Real.exp_injective (by simpa only [rightHalfPlaneMap_re] using congrArg re hxy)
      · simpa only [rightHalfPlaneMap_im] using congrArg im hxy
    · have hreal := congrArg re hxy
      simp only [neg_re, rightHalfPlaneMap_re] at hreal
      linarith [Real.exp_pos x.re, Real.exp_pos y.re]
  · intro hf
    have hfull : range f = univ := hf.isClosed_range.closure_eq.symm.trans hdense.closure_range
    exact zero_notMem_slitPlane (by rw [← hrange, hfull]; exact mem_univ _)
