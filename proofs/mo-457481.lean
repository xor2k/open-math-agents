import OMAStatements.S_mo_457481
import Mathlib

open OMA.S_mo_457481
open Set
open scoped NNReal

namespace OMA.S_mo_457481

-- A small Lipschitz displacement in a fixed direction moves the center of a ball.
-- adapted from `moveInBall` in proofs/Mathoverflow235893.mathoverflow_235893.lean
private theorem moveInDirection (p v : Plane) (hv : ‖v‖ = 1 / 2)
    {r : ℝ} (hr : 0 < r) :
    ∃ e : Plane ≃ₜ Plane, e p ≠ p ∧
      (∀ x ∉ Metric.ball p r, e x = x) ∧
      ∀ x, ∃ t : ℝ, e x = x + t • v := by
  let bump (x : Plane) := max (r - dist x p) 0
  have hbump : LipschitzWith 1 bump := by
    apply LipschitzWith.max_const
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq, show r - dist x p - (r - dist y p) = dist y p - dist x p by ring,
      abs_sub_comm]
    exact abs_dist_sub_le x y p
  let f (x : Plane) := x + bump x • v
  let I := ContinuousLinearEquiv.refl ℝ Plane
  have ha : ApproximatesLinearOn f I.toContinuousLinearMap univ (1 / 2) := by
    intro x _ y _
    change ‖x + bump x • v - (y + bump y • v) - (x - y)‖ ≤
      (↑(1 / 2 : ℝ≥0) : ℝ) * ‖x - y‖
    rw [show x + bump x • v - (y + bump y • v) - (x - y) =
      (bump x - bump y) • v by rw [sub_smul]; abel,
      norm_smul, hv, ← dist_eq_norm, ← dist_eq_norm]
    push_cast
    have h := hbump.dist_le_mul x y
    simp only [NNReal.coe_one, one_mul] at h
    calc
      _ = (1 / 2 : ℝ) * dist (bump x) (bump y) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
  have hnorm : ‖I.symm.toContinuousLinearMap‖₊ = 1 := ContinuousLinearMap.nnnorm_id
  let e := ha.toHomeomorph f (Or.inr (by rw [hnorm]; norm_num))
  refine ⟨e, ?_, ?_, fun x => ⟨bump x, rfl⟩⟩
  · change p + bump p • v ≠ p
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, norm_zero] at hv
      norm_num at hv
    have hb : bump p = r := by simp [bump, hr.le]
    rw [hb]
    intro h
    have h' : r • v = 0 := by
      apply add_left_cancel (a := p)
      simpa using h
    exact (smul_ne_zero hr.ne' hv0) h'
  · intro x hx
    change x + bump x • v = x
    have h : r ≤ dist x p := le_of_not_gt hx
    simp [bump, max_eq_right (sub_nonpos.mpr h)]

private def coordinateSubgroup (L : Plane →L[ℝ] ℝ) : Subgroup OriginGroup where
  carrier := {g | ∀ x : Plane, L (g • x) = L x}
  one_mem' := fun x => by rw [one_smul]
  mul_mem' := fun hg hh x => by rw [mul_smul, hg, hh]
  inv_mem' := by
    intro g hg x
    simpa using (hg (g⁻¹ • x)).symm

-- Local moves along a coordinate fiber give the same common fixed set.
private theorem coordinateClosure (U : Subgroup OriginGroup) (hU : galoisClosure U = U)
    (L : Plane →L[ℝ] ℝ) (v : Plane) (hv : ‖v‖ = 1 / 2) (hLv : L v = 0) :
    galoisClosure (U ⊓ coordinateSubgroup L) = U := by
  let F := MulAction.fixedPoints U Plane
  let V := U ⊓ coordinateSubgroup L
  have hF : IsClosed F := by
    change IsClosed (MulAction.fixedPoints U Plane)
    have h : MulAction.fixedPoints U Plane =
        ⋂ g : U, {x : Plane | (g.val.val : Plane ≃ₜ Plane) x = x} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, MulAction.mem_fixedPoints]
      rfl
    rw [h]
    exact isClosed_iInter fun g => isClosed_eq g.val.val.continuous continuous_id
  have hzero : (0 : Plane) ∈ F :=
    MulAction.mem_fixedPoints.mpr fun g => MulAction.mem_stabilizer_iff.mp g.val.prop
  have hfixed : MulAction.fixedPoints V Plane = F := by
    ext p
    constructor
    · intro hp
      by_contra hpF
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl p hpF
      obtain ⟨e, he, hsupport, hdir⟩ := moveInDirection p v hv hr
      have heF : ∀ x ∈ F, e x = x :=
        fun x hx => hsupport x (fun hb => hball hb hx)
      let g : OriginGroup := ⟨e, MulAction.mem_stabilizer_iff.mpr (heF 0 hzero)⟩
      have hgU : g ∈ U := by
        rw [← hU]
        exact (mem_fixingSubgroup_iff _).mpr heF
      have hgL : g ∈ coordinateSubgroup L := by
        change ∀ x : Plane, L (e x) = L x
        intro x
        obtain ⟨t, ht⟩ := hdir x
        rw [ht, map_add, map_smul, hLv, smul_zero, add_zero]
      exact he ((MulAction.mem_fixedPoints.mp hp) ⟨g, hgU, hgL⟩)
    · intro hp
      exact MulAction.mem_fixedPoints.mpr fun g =>
        (MulAction.mem_fixedPoints.mp hp) ⟨g.val, g.prop.1⟩
  change galoisClosure V = U
  rw [galoisClosure, hfixed]
  exact hU

end OMA.S_mo_457481

theorem OMA.solution : type_of% @OMA.S_mo_457481.main := by
  intro U hU
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h₁ : galoisClosure (U ⊓ coordinateSubgroup L₁) = U :=
    coordinateClosure U hU L₁ (0, 1 / 2) (by norm_num [Prod.norm_def]) rfl
  have h₂ : galoisClosure (U ⊓ coordinateSubgroup L₂) = U :=
    coordinateClosure U hU L₂ (1 / 2, 0) (by norm_num [Prod.norm_def]) rfl
  apply le_antisymm _ bot_le
  intro g hg
  have hg₁ : g ∈ U ⊓ coordinateSubgroup L₁ :=
    Subgroup.mem_sInf.mp hg _ ⟨inf_le_left, h₁⟩
  have hg₂ : g ∈ U ⊓ coordinateSubgroup L₂ :=
    Subgroup.mem_sInf.mp hg _ ⟨inf_le_left, h₂⟩
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  exact Prod.ext (hg₁.2 x) (hg₂.2 x)
