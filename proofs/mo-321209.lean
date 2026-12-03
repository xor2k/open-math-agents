import OMAStatements.S_mo_321209
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_321209.main := by
  let lr : LieRing (Fin 2 → ℂ) :=
    { bracket := fun _ _ => 0
      add_lie := fun _ _ _ => by simp
      lie_add := fun _ _ _ => by simp
      lie_self := fun _ => rfl
      leibniz_lie := fun _ _ _ => by simp }
  let : LieRing (Fin 2 → ℂ) := lr
  let la : LieAlgebra ℂ (Fin 2 → ℂ) :=
    { lie_smul := fun _ _ _ => by
        change (0 : Fin 2 → ℂ) = _ • (0 : Fin 2 → ℂ)
        simp }
  let : LieAlgebra ℂ (Fin 2 → ℂ) := la
  refine ⟨Fin 2 → ℂ, lr, la, inferInstance, ?_, ?_⟩
  · intro h
    have h1 : ∃ I : LieIdeal ℂ (Fin 2 → ℂ), IsAtom I := by
      by_contra hnone
      have hemp : {I : LieIdeal ℂ (Fin 2 → ℂ) | IsAtom I} = ∅ := by
        ext I
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hI => hnone ⟨I, hI⟩
      have htop : (⊤ : LieIdeal ℂ (Fin 2 → ℂ)) = ⊥ := by
        rw [← h.sSup_atoms_eq_top, hemp, sSup_empty]
      have hne : (1 : Fin 2 → ℂ) ≠ 0 := one_ne_zero
      have hmem : (1 : Fin 2 → ℂ) ∈ (⊤ : LieIdeal ℂ (Fin 2 → ℂ)) := trivial
      rw [htop] at hmem
      exact hne hmem
    obtain ⟨I, hI⟩ := h1
    have hnab := h.non_abelian_of_isAtom I hI
    apply hnab
    refine ⟨fun x y => ?_⟩
    rfl
  · have htriv : LieModule.IsTrivial (Fin 2 → ℂ)
        ((Fin 2 → ℂ) ⊗[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))) := by
      refine ⟨fun x m => ?_⟩
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul a bc =>
        induction bc using TensorProduct.induction_on with
        | zero => simp
        | tmul b c =>
          simp
          change (0 : Fin 2 → ℂ) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c) +
            a ⊗ₜ[ℂ] ((0 : Fin 2 → ℂ) ⊗ₜ[ℂ] c + b ⊗ₜ[ℂ] (0 : Fin 2 → ℂ)) = 0
          simp
        | add bc1 bc2 h1 h2 =>
          rw [TensorProduct.tmul_add, lie_add, h1, h2, add_zero]
      | add m1 m2 h1 h2 =>
        rw [lie_add, h1, h2, add_zero]
    have hmax : LieModule.maxTrivSubmodule ℂ (Fin 2 → ℂ)
        ((Fin 2 → ℂ) ⊗[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))) = ⊤ :=
      (LieModule.isTrivial_iff_max_triv_eq_top ℂ (Fin 2 → ℂ) _).mp htriv
    rw [hmax]
    have htop_rank : Module.finrank ℂ
        (⊤ : LieSubmodule ℂ (Fin 2 → ℂ) ((Fin 2 → ℂ) ⊗[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))) =
        Module.finrank ℂ ((Fin 2 → ℂ) ⊗[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))) := by
      change Module.finrank ℂ
        ((⊤ : LieSubmodule ℂ (Fin 2 → ℂ) ((Fin 2 → ℂ) ⊗[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))).toSubmodule) = _
      rw [LieSubmodule.top_toSubmodule]
      exact LinearEquiv.finrank_eq Submodule.topEquiv
    rw [htop_rank, Module.finrank_tensorProduct, Module.finrank_tensorProduct,
      Module.finrank_fin_fun]
