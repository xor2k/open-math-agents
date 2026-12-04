import OMAStatements.S_mo_291589

open OMA.S_mo_291589

theorem OMA.solution : type_of% @OMA.S_mo_291589.main := by
  intro K _ _ _ _ E _ _ Γ _ v _
  let I := inertia (K := K) v
  let r : I →* (E ≃ₐ[K] E) :=
    (AlgEquiv.restrictNormalHom E).comp I.subtype
  have hr : E.fixingSubgroup.subgroupOf I = r.ker := by
    ext σ
    change (∀ x : E,
      (↑σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) x = (x : AlgebraicClosure K)) ↔ r σ = 1
    have eval (x : E) :
        ((r σ x : E) : AlgebraicClosure K) =
          (↑σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) x := by
      simp [r, AlgEquiv.restrictNormalHom, AlgEquiv.restrictNormal_apply]
    constructor
    · intro h
      ext x
      rw [eval]
      exact h x
    · intro h x
      rw [← eval, h]
      rfl
  change (E.fixingSubgroup.subgroupOf I).Normal ∧
    Finite (I ⧸ E.fixingSubgroup.subgroupOf I)
  rw [hr]
  refine ⟨inferInstance, ?_⟩
  exact Finite.of_injective _ (QuotientGroup.kerLift_injective r)
