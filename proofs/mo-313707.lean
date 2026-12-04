import OMAStatements.S_mo_313707

open OMA.S_mo_313707
open CategoryTheory CategoryTheory.Limits
open Submodule
open scoped TensorProduct

noncomputable def omaBoundaryToCycles (N : Type) [AddCommGroup N] [Module S N] :
    ((LinearMap.ker t →₀ S) ⊗[S] N) →ₗ[S] (tensorBoundary (N := N)).ker :=
  (freeBoundary.rTensor N).codRestrict _ (fun x => by
    change (tensorComplex N).g.hom ((tensorComplex N).f.hom x) = 0
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (tensorComplex N).zero) x)

theorem OMA.solution : type_of% @OMA.S_mo_313707.main := by
  intro N _ _ p hp
  let : HasQuotient (↥(tensorBoundary (N := N)).ker)
      (Submodule S ↥(tensorBoundary (N := N)).ker) :=
    @Submodule.hasQuotient S (↥(tensorBoundary (N := N)).ker) _ _ _
  refine ⟨(ModuleCat.cokernelIsoRangeQuotient _).trans (?_ ≪≫ (ShortComplex.moduleCatHomologyIso (tensorComplex N)).symm)⟩
  change ModuleCat.of S (↥(tensorBoundary (N := N)).ker ⧸ (cycleComparison p).range) ≅
    ModuleCat.of S (↥(tensorBoundary (N := N)).ker ⧸ (omaBoundaryToCycles N).range)
  have heq : (cycleComparison p).range = (omaBoundaryToCycles N).range := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      refine ⟨Finsupp.single z 1 ⊗ₜ[S] p 1, ?_⟩
      apply Subtype.ext
      change freeBoundary (Finsupp.single z 1) ⊗ₜ[S] p 1 = (z : P) ⊗ₜ[S] p 1
      simp [freeBoundary]
    · rintro _ ⟨x, rfl⟩
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul u n =>
        obtain ⟨a, rfl⟩ := hp n
        refine ⟨a • Finsupp.linearCombination S id u, ?_⟩
        apply Subtype.ext
        change ((a • Finsupp.linearCombination S id u : t.ker) : P) ⊗ₜ[S] p 1 =
          freeBoundary u ⊗ₜ[S] p a
        have hpa : p a = a • p 1 := by
          rw [← map_smul, smul_eq_mul, mul_one]
        rw [hpa]
        simpa [freeBoundary] using
          (TensorProduct.smul_tmul (R := S) a (↑(Finsupp.linearCombination S id u) : P) (p 1))
      | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
  rw [heq]
