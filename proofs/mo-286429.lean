import OMAStatements.S_mo_286429

open OMA.S_mo_286429
open scoped TensorProduct

lemma int_balancing_eq_bot {R : Type} [Ring R] :
    balancing (Int.castRingHom R) = ⊥ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change (n : R) ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ) - (1 : R) ⊗ₜ[ℤ] MulOpposite.op (n : R) ∈
      (⊥ : Submodule (Enveloping R) (Enveloping R))
    rw [Submodule.mem_bot]
    apply sub_eq_zero.mpr
    have h₁ : (n : R) = n • (1 : R) := by simp
    have h₂ : MulOpposite.op (n : R) = n • (1 : Rᵐᵒᵖ) := by
      rw [h₁]
      simp
    conv_lhs => rw [h₁]
    rw [h₂, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  · exact bot_le

theorem OMA.solution : type_of% @OMA.S_mo_286429.main := by
  intro H
  let R : RingCat := RingCat.of ℤ
  let E := Enveloping R
  let s : ℤ →+* R := Int.castRingHom R
  have hs : balancing s = ⊥ := int_balancing_eq_bot
  let v : (E ⧸ balancing s) →ₗ[E] E :=
    (balancing s).liftQ LinearMap.id (by rw [hs]; exact bot_le)
  obtain ⟨T, p, ε, hε⟩ := H R E
  obtain ⟨f, hf, _⟩ := hε R s v
  obtain ⟨g, hg, _⟩ := hε R s 0
  have he : v ((balancing s).mkQ (1 : E)) = 0 :=
    (hf.2 1).symm.trans (hg.2 1)
  have hz : (1 : E) = 0 := by
    change v (Submodule.Quotient.mk (1 : E)) = 0 at he
    simpa only [v, Submodule.liftQ_apply, LinearMap.id_apply] using he
  have hc := congrArg (Algebra.TensorProduct.lid ℤ ℤᵐᵒᵖ) hz
  exact one_ne_zero (by simpa only [map_one, map_zero] using hc)
