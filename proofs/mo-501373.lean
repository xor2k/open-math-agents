import OMAStatements.S_mo_501373
import Mathlib

open CategoryTheory TensorProduct

namespace OMA_Helpers
open OMA.S_mo_501373

noncomputable def comp {C : Type} [Category.{0} C] {r : ℕ} (D : Charts C r) (i : C) :
    D.extended.obj i ≃+ D.topological.obj i :=
  (D.e i).symm.trans
    ((TensorProduct.piScalarRight (D.A i) (D.A i) (D.B i) (Fin r)).toAddEquiv.trans (D.t i))

lemma comp_tmul {C : Type} [Category.{0} C] {r : ℕ} (D : Charts C r) (i : C) (b : D.B i)
    (v : Fin r → D.A i) :
    comp D i (D.e i (b ⊗ₜ[D.A i] v)) = D.t i (fun l => algebraMap (D.A i) (D.B i) (v l) * b) := by
  simp [comp, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Algebra.smul_def]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_501373.main := by
  refine ⟨?_, ?_⟩
  · intro Y _ _ _ _ _
    constructor
    intro x y
    have key : ∀ z : Y, z = 0 := by
      intro z
      have hc : Continuous (fun c : ℂ => c • z) := continuous_id.smul continuous_const
      have := IsPreconnected.constant (isPreconnected_univ (α := ℂ)) hc.continuousOn
        (x := 1) (y := 0) trivial trivial
      simpa using this
    rw [key x, key y]
  · intro C _ r D
    let iso : D.extended ≅ D.topological :=
      NatIso.ofComponents (fun i => (comp D i).toAddCommGrpIso) (by
        intro i j f
        ext x
        obtain ⟨y, rfl⟩ := (D.e i).surjective x
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul b v =>
          show comp D j (D.extended.map f (D.e i (b ⊗ₜ v))) =
            D.topological.map f (comp D i (D.e i (b ⊗ₜ v)))
          rw [D.changeE, comp_tmul, comp_tmul, D.changeT]
          congr 1
          funext l
          simp only [OMA.S_mo_501373.act, Function.comp, map_sum, map_mul, Finset.sum_mul, D.compat]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          ring
        | add y z hy hz =>
          simp only [map_add] at hy hz ⊢
          rw [hy, hz])
    refine ⟨iso, ?_, ?_⟩
    · intro i b v
      exact comp_tmul D i b v
    · intro T _ F
      exact ⟨F.mapIso iso⟩
