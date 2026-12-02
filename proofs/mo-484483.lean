import OMAStatements.S_mo_484483
import Mathlib

namespace HH
open TensorAlgebra
lemma inj {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (I : Ideal (TensorAlgebra k V)) [I.IsTwoSided] (hI : OMA.S_mo_484483.Quadratic I) :
    Function.Injective ((Ideal.Quotient.mkₐ k I).toLinearMap.comp (ι k)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨S, hS, rfl⟩ := hI
  have hmem : ι k v ∈ Ideal.span {x | ∃ q ∈ S, ∃ a : TensorAlgebra k V, x = q * a} := by
    simpa [Ideal.Quotient.eq_zero_iff_mem] using hv
  letI : Module kᵐᵒᵖ V := Module.compHom V (RingEquiv.toOpposite k).symm.toRingHom
  haveI : IsCentralScalar k V := ⟨fun r m => rfl⟩
  let f := (toTrivSqZeroExt (R := k) (M := V))
  have hq : ∀ q ∈ OMA.S_mo_484483.quadrics k V, f q = 0 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨u, w⟩, rfl⟩ := hx
      simp [f, map_mul, toTrivSqZeroExt_ι]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hx]
  have hle : Ideal.span {x | ∃ q ∈ S, ∃ a : TensorAlgebra k V, x = q * a} ≤ RingHom.ker f.toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨q, hqS, a, rfl⟩
    simp [RingHom.mem_ker, map_mul, hq q (hS hqS)]
  have := hle hmem
  rw [RingHom.mem_ker] at this
  have h2 : f (ι k v) = TrivSqZeroExt.inr v := toTrivSqZeroExt_ι v
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [h2] at this
  exact TrivSqZeroExt.inr_injective (this.trans (TrivSqZeroExt.inr_zero _).symm)
end HH

open TensorAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_484483.main := by
  intro k V _ _ _ I J _ _ hI hJ E jI jJ hE
  have iI : Function.Injective jI := HH.inj I hI
  have iJ : Function.Injective jJ := HH.inj J hJ
  have fwd : ∀ v, ∃ w, jJ w = E (jI v) := by
    intro v
    have : E (jI v) ∈ jJ.range := hE ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v)
    exact this
  have bwd : ∀ w, ∃ v, jI v = E.symm (jJ w) := by
    intro w
    have : jJ w ∈ jI.range.map E.toLinearMap := hE ▸ LinearMap.mem_range_self _ w
    obtain ⟨y, ⟨v, rfl⟩, hy⟩ := this
    exact ⟨v, by rw [← hy]; simp⟩
  choose fe hfe using fwd
  choose be hbe using bwd
  have fl : IsLinearMap k fe := ⟨fun x y => iJ (by simp [hfe, map_add]), fun r x => iJ (by simp [hfe, map_smul])⟩
  have e1 : ∀ v, be (fe v) = v := fun v => iI (by rw [hbe, hfe]; simp)
  have e2 : ∀ w, fe (be w) = w := fun w => iJ (by rw [hfe, hbe]; simp)
  let e : V ≃ₗ[k] V := { fl.mk' fe with invFun := be, left_inv := e1, right_inv := e2 }
  let F1 := lift k ((ι k).comp e.toLinearMap)
  let F2 := lift k ((ι k).comp e.symm.toLinearMap)
  have h12 : F1.comp F2 = AlgHom.id k _ := by ext v; simp [F1, F2]
  have h21 : F2.comp F1 = AlgHom.id k _ := by ext v; simp [F1, F2]
  let F : TensorAlgebra k V ≃ₐ[k] TensorAlgebra k V := AlgEquiv.ofAlgHom F1 F2 h12 h21
  have hFv : ∀ v, F (ι k v) = ι k (e v) := fun v => by simp [F, F1]
  have comm : ∀ a, Ideal.Quotient.mkₐ k J (F a) = E (Ideal.Quotient.mkₐ k I a) := by
    have : (Ideal.Quotient.mkₐ k J).comp F.toAlgHom = E.toAlgHom.comp (Ideal.Quotient.mkₐ k I) := by
      ext v
      have := hfe v
      simp only [jI, jJ, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at this
      simp only [Ideal.Quotient.mkₐ_eq_mk] at this
      simp [hFv]
      exact this
    intro a; exact congrArg (fun φ => φ a) this
  refine ⟨e, F, hFv, comm, ?_⟩
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    have := comm x
    simp only [Ideal.Quotient.mkₐ_eq_mk] at this
    simp [this, Ideal.Quotient.eq_zero_iff_mem.2 hx]
  · intro y hy
    have hx : F.symm y ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := comm (F.symm y)
      simp only [Ideal.Quotient.mkₐ_eq_mk, AlgEquiv.apply_symm_apply, Ideal.Quotient.eq_zero_iff_mem.2 hy] at this
      exact E.injective (by simpa using this.symm)
    have := Ideal.mem_map_of_mem F.toRingHom hx
    simpa using this
