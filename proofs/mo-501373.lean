import OMAStatements.S_mo_501373

namespace OMA.S_mo_501373

open CategoryTheory TensorProduct
open scoped TensorProduct
variable {C : Type} [Category.{0} C] {r : ℕ}

namespace Pf

variable {C : Type} [Category.{0} C] {r : ℕ}

noncomputable def comp (D : Charts C r) (i : C) : D.extended.obj i ≃+ D.topological.obj i :=
  (D.e i).symm.trans
    ((TensorProduct.piScalarRight (D.A i) (D.A i) (D.B i) (Fin r)).toAddEquiv.trans (D.t i))

lemma comp_e (D : Charts C r) (i : C) (y : D.B i ⊗[D.A i] (Fin r → D.A i)) :
    comp D i (D.e i y) =
      D.t i (TensorProduct.piScalarRight (D.A i) (D.A i) (D.B i) (Fin r) y) := by
  simp [comp]

lemma comp_e_tmul (D : Charts C r) (i : C) (b : D.B i) (v : Fin r → D.A i) :
    comp D i (D.e i (b ⊗ₜ[D.A i] v)) = D.t i (fun l => algebraMap (D.A i) (D.B i) (v l) * b) := by
  rw [comp_e]
  congr 1
  ext l
  simp [Algebra.smul_def]

noncomputable def iso (D : Charts C r) : D.extended ≅ D.topological :=
  NatIso.ofComponents (fun i => (comp D i).toAddCommGrpIso) (by
    intro i j f
    ext x
    obtain ⟨y, rfl⟩ := (D.e i).surjective x
    simp only [AddEquiv.toAddCommGrpIso_hom, CategoryTheory.comp_apply,
      AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_coe]
    show comp D j (D.extended.map f (D.e i y)) = D.topological.map f (comp D i (D.e i y))
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
      rw [D.changeE, comp_e_tmul, comp_e_tmul, D.changeT]
      congr 1
      ext l
      simp only [act, Function.comp_apply, map_sum, map_mul, D.compat, Finset.sum_mul, mul_assoc]
    | add y₁ y₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂])

end Pf

theorem main_proof :
    (∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
      [DiscreteTopology Y] [ContinuousSMul ℂ Y], Subsingleton Y) ∧
    (∀ {C : Type} [Category.{0} C] (r : ℕ) (D : Charts C r),
      ∃ e : D.extended ≅ D.topological,
        (∀ (i : C) (b : D.B i) (v : Fin r → D.A i),
          e.hom.app i (D.e i (b ⊗ₜ[D.A i] v)) =
            D.t i (fun l => algebraMap (D.A i) (D.B i) (v l) * b)) ∧
        (∀ {T : Type 1} [Category.{1} T] (F : (C ⥤ AddCommGrpCat.{0}) ⥤ T),
          Nonempty (F.obj D.extended ≅ F.obj D.topological))) := by
  refine ⟨?_, ?_⟩
  · intro Y _ _ _ _ _
    have h0 : ∀ y : Y, y = 0 := by
      intro y
      have hc : Continuous fun c : ℂ => c • y := continuous_id.smul continuous_const
      have := PreconnectedSpace.constant inferInstance hc (x := 1) (y := 0)
      simpa using this
    exact ⟨fun a b => by rw [h0 a, h0 b]⟩
  · intro C _ r D
    refine ⟨Pf.iso D, ?_, fun F => ⟨F.mapIso (Pf.iso D)⟩⟩
    intro i b v
    show Pf.comp D i (D.e i (b ⊗ₜ[D.A i] v)) = _
    exact Pf.comp_e_tmul D i b v

end OMA.S_mo_501373

theorem OMA.solution : type_of% @OMA.S_mo_501373.main := OMA.S_mo_501373.main_proof
