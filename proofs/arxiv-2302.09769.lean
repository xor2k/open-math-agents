import OMAStatements.S_arxiv_2302_09769

open scoped TensorProduct
open Coalgebra TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_09769.main) := by
  intro h
  have hAb : OMA.S_arxiv_2302_09769.IsAbelianExtension ℂ ℂ := by
    refine ⟨ℂ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      BialgHom.id ℂ ℂ, BialgHom.id ℂ ℂ, Function.injective_id, Function.surjective_id,
      ?_, ?_⟩
    · ext a
      simp only [BialgHom.coe_id, Set.range_id, Set.mem_univ, Set.mem_ofPred_eq, true_iff]
      have ha : comul (R := ℂ) a = a ⊗ₜ[ℂ] (1 : ℂ) := by
        calc comul (R := ℂ) a = (1 : ℂ) ⊗ₜ[ℂ] a := by simp
          _ = (1 : ℂ) ⊗ₜ[ℂ] (a • (1 : ℂ)) := by simp
          _ = (a • (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ) := (TensorProduct.smul_tmul a (1 : ℂ) (1 : ℂ)).symm
          _ = a ⊗ₜ[ℂ] (1 : ℂ) := by simp
      simp [ha]
      rfl
    · have hker : (BialgHom.id ℂ ℂ).toLinearMap.ker = ⊥ := by
        ext y
        simp only [LinearMap.mem_ker, Submodule.mem_bot]
        rfl
      rw [hker]
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · intro hx
        rw [hx]
        exact Submodule.zero_mem _
      · intro hx
        have hsub : {y : ℂ | ∃ (a z : ℂ), counit (R := ℂ) z = 0 ∧ y = a * BialgHom.id ℂ ℂ z} ⊆ {0} := by
          rintro y ⟨a, z, hz, rfl⟩
          have hz0 : z = 0 := by simpa using hz
          simp [hz0]
        have hle : Submodule.span ℂ {y : ℂ | ∃ (a z : ℂ), counit (R := ℂ) z = 0 ∧ y = a * BialgHom.id ℂ ℂ z} ≤ ⊥ := by
          calc Submodule.span ℂ _ ≤ Submodule.span ℂ ({0} : Set ℂ) := Submodule.span_mono hsub
            _ = ⊥ := by simp
        exact hle hx
  have hsub_tp : Subsingleton (ℂ ⊗[ℂ] PUnit) := by
    refine ⟨fun x y => ?_⟩
    have hz : ∀ z : ℂ ⊗[ℂ] PUnit, z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul a u =>
        have hu : u = 0 := Subsingleton.elim u 0
        rw [hu, TensorProduct.tmul_zero]
      | add x y hx hy => simp [hx, hy]
    rw [hz x, hz y]
  let M : OMA.S_arxiv_2302_09769.YetterDrinfeld (k := ℂ) (A := ℂ) (V := PUnit) :=
    { action :=
        { toFun := fun _ => 0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => Subsingleton.elim _ _ }
      coaction := 0
      counital := fun _ => Subsingleton.elim _ _
      coassociative := fun _ => Subsingleton.elim _ _
      compatibility := fun _ _ => @Subsingleton.elim _ hsub_tp _ _ }
  obtain ⟨n, b, _, hn, _⟩ := h ℂ inferInstance inferInstance inferInstance
    ℂ inferInstance inferInstance inferInstance hAb
    PUnit inferInstance inferInstance inferInstance M
  have hne : b ⟨0, by omega⟩ ≠ 0 := b.ne_zero _
  exact hne (Subsingleton.elim _ _)
