import OMAStatements.S_arxiv_2207_10072
import Mathlib

open OMA.S_arxiv_2207_10072
open scoped Gradient InnerProductSpace ContDiff

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_10072.main := by
  intro E _ _ _ f x₀ U hU hx₀ hf _ hnoncrit hind
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hclosed : Metric.closedBall x₀ r ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith : r < ε)).trans hball
  let a : E → E := fun x => x - x₀
  let g : E → E := ∇ f
  let v : E → E := fun x =>
    ⟪g x, g x⟫_ℝ • a x - ⟪a x, g x⟫_ℝ • g x
  have ha : ContDiffOn ℝ ∞ a U := by
    dsimp [a]
    fun_prop
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) U := by
    exact hf.fderiv_of_isOpen hU (by simp)
  have hg : ContDiffOn ℝ ∞ g U := by
    change ContDiffOn ℝ ∞ (fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)) U
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hdf
  have hv : ContDiffOn ℝ ∞ v U :=
    ((ContDiffOn.inner ℝ hg hg).smul ha).sub ((ContDiffOn.inner ℝ ha hg).smul hg)
  refine ⟨r, hr, hclosed, v, hv.mono (fun x hx => hclosed hx.1), ?_⟩
  intro x hx hlevel hne
  have hxU := hclosed hx
  have hgpos : 0 < ⟪g x, g x⟫_ℝ :=
    real_inner_self_pos.mpr (hnoncrit x hxU hne)
  have hform (w : E) : fderiv ℝ f x w = ⟪g x, w⟫_ℝ := by
    change fderiv ℝ f x w = ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x), w⟫_ℝ
    have h := (InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ f x)
    exact (congrArg (fun L : E →L[ℝ] ℝ => L w) h).symm
  have horth : ⟪g x, v x⟫_ℝ = 0 := by
    dsimp [v]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (g x) (a x)]
    ring
  have hvne : v x ≠ 0 := by
    intro hz
    have hl := hind x hxU hlevel hne
    rw [Fintype.linearIndependent_iff] at hl
    have hsum : ∑ i : Fin 2, (![⟪g x, g x⟫_ℝ, -⟪a x, g x⟫_ℝ] : Fin 2 → ℝ) i •
        (![a x, g x] : Fin 2 → E) i = 0 := by
      simpa [v, Fin.sum_univ_two, sub_eq_add_neg] using hz
    have hh := hl _ hsum 0
    exact hgpos.ne' (by simpa using hh)
  have hpos : 0 < ⟪v x, v x⟫_ℝ := real_inner_self_pos.mpr hvne
  have heq : ⟪v x, v x⟫_ℝ = ⟪g x, g x⟫_ℝ * ⟪a x, v x⟫_ℝ := by
    calc
      ⟪v x, v x⟫_ℝ =
          ⟪⟪g x, g x⟫_ℝ • a x - ⟪a x, g x⟫_ℝ • g x, v x⟫_ℝ := rfl
      _ = _ := by rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        horth, mul_zero, sub_zero]
  refine ⟨(hform _).trans horth, ?_, ?_⟩
  · change 0 < ⟪a x, v x⟫_ℝ
    exact pos_of_mul_pos_right (heq ▸ hpos) hgpos.le
  · intro w hw haw
    change ⟪a x, w⟫_ℝ = 0 at haw
    rw [hform] at hw
    dsimp [v]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      hw, haw, mul_zero, mul_zero, sub_zero]
