import OMAStatements.S_mo_321989
import Mathlib

namespace OMA.H321989

lemma line2 (G : ℝ × ℝ → ℝ) (hG : Differentiable ℝ G) (t x : ℝ) :
    deriv (fun z => G (t, z)) x = fderiv ℝ G (t, x) (0, 1) := by
  have h1 : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((hG (t, x)).hasFDerivAt.comp_hasDerivAt x h1).deriv

lemma line1 (G : ℝ × ℝ → ℝ) (hG : Differentiable ℝ G) (t x : ℝ) :
    deriv (fun s => G (s, x)) t = fderiv ℝ G (t, x) (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hG (t, x)).hasFDerivAt.comp_hasDerivAt t h1).deriv

end OMA.H321989

theorem OMA.solution : type_of% @OMA.S_mo_321989.main := by
  open OMA.H321989 in
  intro T hT ⟨f, hf, h0, hb, heq⟩
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hF1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  set G : ℝ × ℝ → ℝ := fun p => fderiv ℝ f p (0, 1) with hGdef
  have hG : ContDiff ℝ 1 G := hF1.clm_apply contDiff_const
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hP : Continuous fun p : ℝ × ℝ => fderiv ℝ f p (1, 0) :=
    (hF1.continuous).clm_apply continuous_const
  have hQ : Continuous fun p : ℝ × ℝ => fderiv ℝ G p (0, 1) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hφ : Continuous fun p : ℝ × ℝ => 4 * fderiv ℝ f p (1, 0) * fderiv ℝ G p (0, 1) :=
    (continuous_const.mul hP).mul hQ
  have hEq : Set.EqOn (fun p : ℝ × ℝ => 4 * fderiv ℝ f p (1, 0) * fderiv ℝ G p (0, 1))
      (fun _ => 1) (Set.Ico (0 : ℝ) T ×ˢ Set.Ioo (-1 : ℝ) 1) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have := heq t ht x hx
    rw [line1 f hfd, show (fun y => deriv (fun z => f (t, z)) y) = fun y => G (t, y) from
      funext fun y => line2 f hfd t y, line2 G hGd] at this
    exact this
  have hcl := hEq.closure hφ continuous_const
  have hx0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hmem : (T, (0:ℝ)) ∈ closure (Set.Ico (0 : ℝ) T ×ˢ Set.Ioo (-1 : ℝ) 1) := by
    rw [closure_prod_eq, closure_Ico hT.ne, closure_Ioo (by norm_num)]
    exact ⟨⟨hT.le, le_rfl⟩, by constructor <;> norm_num⟩
  have h1 := hcl hmem
  simp only at h1
  have hzero : fderiv ℝ G (T, 0) (0, 1) = 0 := by
    rw [← line2 G hGd]
    have : (fun y => G (T, y)) =ᶠ[nhds (0:ℝ)] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)] with y hy
      have e : (fun z => f (T, z)) =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using h0 z hz
      show fderiv ℝ f (T, y) (0, 1) = 0
      rw [← line2 f hfd]
      exact e.deriv_eq.trans (deriv_const _ _)
    exact this.deriv_eq.trans (deriv_const _ _)
  rw [hzero] at h1
  simp at h1
