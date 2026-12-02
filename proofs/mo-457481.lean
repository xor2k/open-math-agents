import OMAStatements.S_mo_457481
import Mathlib

namespace H457481
open OMA.S_mo_457481 Metric

noncomputable def uA (F : Set Plane) (p : Plane) : Plane := (infDist p F / 2, 0)
noncomputable def uB (F : Set Plane) (p : Plane) : Plane := (0, infDist p F / 2)

lemma lipA (F : Set Plane) : LipschitzWith (1/2 : NNReal) (uA F) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have h := (Metric.lipschitz_infDist_pt F).dist_le_mul p q
  simp only [uA]
  rw [Prod.dist_eq (x := (_, _)), dist_self]
  simp only [NNReal.coe_one, one_mul, NNReal.coe_div] at *
  rw [max_le_iff]; constructor
  · rw [Real.dist_eq] at *; rw [← sub_div, abs_div, abs_two, NNReal.coe_ofNat]; linarith
  · positivity

lemma lipB (F : Set Plane) : LipschitzWith (1/2 : NNReal) (uB F) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have h := (Metric.lipschitz_infDist_pt F).dist_le_mul p q
  simp only [uB]
  rw [Prod.dist_eq (x := (_, _)), dist_self]
  simp only [NNReal.coe_one, one_mul, NNReal.coe_div] at *
  rw [max_le_iff]; constructor
  · positivity
  · rw [Real.dist_eq] at *; rw [← sub_div, abs_div, abs_two, NNReal.coe_ofNat]; linarith

lemma normid : ‖((ContinuousLinearEquiv.refl ℝ Plane).symm : Plane →L[ℝ] Plane)‖₊ = 1 := by
  simp

noncomputable def gA (F : Set Plane) : Plane ≃ₜ Plane :=
  ApproximatesLinearOn.toHomeomorph (fun p => p + uA F p)
    (f' := ContinuousLinearEquiv.refl ℝ Plane) (c := 1/2)
    (by
      apply LipschitzOnWith.approximatesLinearOn
      have : ((fun p => p + uA F p) - ⇑((ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane))) = uA F := by
        ext p <;> simp
      rw [this]; exact (lipA F).lipschitzOnWith)
    (Or.inr (by rw [normid]; norm_num))

noncomputable def gB (F : Set Plane) : Plane ≃ₜ Plane :=
  ApproximatesLinearOn.toHomeomorph (fun p => p + uB F p)
    (f' := ContinuousLinearEquiv.refl ℝ Plane) (c := 1/2)
    (by
      apply LipschitzOnWith.approximatesLinearOn
      have : ((fun p => p + uB F p) - ⇑((ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane))) = uB F := by
        ext p <;> simp
      rw [this]; exact (lipB F).lipschitzOnWith)
    (Or.inr (by rw [normid]; norm_num))

lemma gA_apply (F : Set Plane) (p : Plane) : gA F p = p + uA F p := rfl
lemma gB_apply (F : Set Plane) (p : Plane) : gB F p = p + uB F p := rfl


def VS (U : Subgroup OriginGroup) (π : Plane → ℝ) : Subgroup OriginGroup where
  carrier := {k | k ∈ U ∧ ∀ p, π (((k : OriginGroup) : Plane ≃ₜ Plane) p) = π p}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨U.mul_mem ha hb, fun p => ?_⟩
    change π ((a : Plane ≃ₜ Plane) ((b : Plane ≃ₜ Plane) p)) = π p
    rw [ha', hb']
  one_mem' := ⟨U.one_mem, fun p => rfl⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨U.inv_mem ha, fun p => ?_⟩
    have := ha' (((a⁻¹ : OriginGroup) : Plane ≃ₜ Plane) p)
    have e : ((a : Plane ≃ₜ Plane) (((a⁻¹ : OriginGroup) : Plane ≃ₜ Plane) p)) = p := by
      change ((a * a⁻¹ : OriginGroup) : Plane ≃ₜ Plane) p = p
      rw [mul_inv_cancel]; rfl
    rw [e] at this; exact this.symm

lemma smul_eq (U : Subgroup OriginGroup) (u : U) (p : Plane) :
    u • p = (((u : OriginGroup) : Plane ≃ₜ Plane) p) := rfl

lemma closure_VS (U : Subgroup OriginGroup) (hU : galoisClosure U = U) (π : Plane → ℝ)
    (g : Plane ≃ₜ Plane) (hgF : ∀ p ∈ MulAction.fixedPoints U Plane, g p = p)
    (hgm : ∀ p ∉ MulAction.fixedPoints U Plane, g p ≠ p) (hπ : ∀ p, π (g p) = π p)
    (h0 : (0 : Plane) ∈ MulAction.fixedPoints U Plane) :
    VS U π ≤ U ∧ galoisClosure (VS U π) = U := by
  refine ⟨fun k hk => hk.1, ?_⟩
  have g0 : g ∈ OriginGroup := hgF 0 h0
  let a : OriginGroup := ⟨g, g0⟩
  have aU : a ∈ U := by
    rw [← hU]
    intro x
    exact hgF x.1 x.2
  have aV : a ∈ VS U π := ⟨aU, hπ⟩
  have hfix : MulAction.fixedPoints (VS U π) Plane = MulAction.fixedPoints U Plane := by
    ext p
    constructor
    · intro hp
      by_contra hn
      exact hgm p hn (hp ⟨a, aV⟩)
    · intro hp k
      exact hp ⟨k.1, k.2.1⟩
  unfold galoisClosure at *
  rw [hfix, hU]

lemma fix_closed (U : Subgroup OriginGroup) : IsClosed (MulAction.fixedPoints U Plane) := by
  have : MulAction.fixedPoints U Plane = ⋂ u : U, {p | (((u : OriginGroup) : Plane ≃ₜ Plane) p) = p} := by
    ext p; simp [MulAction.mem_fixedPoints, smul_eq]
  rw [this]
  exact isClosed_iInter fun u => isClosed_eq (Homeomorph.continuous _) continuous_id

lemma zero_fix (U : Subgroup OriginGroup) : (0 : Plane) ∈ MulAction.fixedPoints U Plane := by
  intro u
  exact (u : OriginGroup).2

theorem sol : type_of% @OMA.S_mo_457481.main := by
  intro U hU
  set F := MulAction.fixedPoints U Plane with hF
  have hc := fix_closed U
  have h0 := zero_fix U
  have hne : F.Nonempty := ⟨0, h0⟩
  have inF : ∀ p ∈ F, infDist p F = 0 := fun p hp => infDist_zero_of_mem hp
  have outF : ∀ p ∉ F, 0 < infDist p F := fun p hp => (hc.notMem_iff_infDist_pos hne).1 hp
  have A := closure_VS U hU Prod.snd (gA F)
    (fun p hp => by rw [gA_apply]; simp [uA, inF p hp])
    (fun p hp h => by
      have := congrArg Prod.fst h
      rw [gA_apply] at this; simp [uA] at this; linarith [outF p hp])
    (fun p => by rw [gA_apply]; simp [uA]) h0
  have B := closure_VS U hU Prod.fst (gB F)
    (fun p hp => by rw [gB_apply]; simp [uB, inF p hp])
    (fun p hp h => by
      have := congrArg Prod.snd h
      rw [gB_apply] at this; simp [uB] at this; linarith [outF p hp])
    (fun p => by rw [gB_apply]; simp [uB]) h0
  rw [eq_bot_iff]
  intro k hk
  rw [Subgroup.mem_sInf] at hk
  have k1 := (hk _ A).2
  have k2 := (hk _ B).2
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  ext p
  · exact k2 p
  · exact k1 p

end H457481

theorem OMA.solution : type_of% @OMA.S_mo_457481.main := H457481.sol
