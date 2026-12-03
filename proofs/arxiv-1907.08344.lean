import OMAStatements.S_arxiv_1907_08344
import Mathlib

-- helper lemmas...

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344.main := by
  intro R _ _ _ I _ N
  set J : Ideal R := IsLocalRing.maximalIdeal R ^ N
  let g : R →ₗ[R] (R ⧸ I) × (R ⧸ J) := (Submodule.mkQ I).prod (Submodule.mkQ J)
  have hker : LinearMap.ker g = I ⊓ J := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  let f : (R ⧸ (I ⊓ J)) →ₗ[R] (R ⧸ I) × (R ⧸ J) :=
    Submodule.liftQ (I ⊓ J) g (le_of_eq hker.symm)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot (I ⊓ J) g (le_of_eq hker.symm) (le_of_eq hker)
  calc
    Module.length R (R ⧸ (I ⊓ J)) ≤ Module.length R ((R ⧸ I) × (R ⧸ J)) :=
      Module.length_le_of_injective f hf
    _ = Module.length R (R ⧸ I) + Module.length R (R ⧸ J) :=
      Module.length_prod R (R ⧸ I) (R ⧸ J)
