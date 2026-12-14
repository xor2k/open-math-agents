import OMAStatements.S_mo_348436
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fintype.Prod

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_348436.main := by
  have hn : ¬ DiscreteTopology (ℕ → Bool) := by
    intro h
    haveI : Finite (ℕ → Bool) := finite_of_compact_of_discrete
    exact not_finite (ℕ → Bool)
  refine ⟨hn, ?_⟩
  intro hp
  let F : ℕ → Type := fun _ => Bool
  let L := isLimitOfPreserves TopCat.discrete (Types.productLimitCone F).isLimit
  let s : Cone (Discrete.functor F ⋙ TopCat.discrete) :=
    { pt := TopCat.of (ℕ → Bool)
      π := Discrete.natTrans fun i =>
        TopCat.ofHom (Y := Bool) ⟨fun x : ℕ → Bool => x i.as, continuous_apply i.as⟩ }
  let f : (ℕ → Bool) → (ℕ → Bool) := fun x => L.lift s x
  have hf : f = id := by
    funext x i
    exact ConcreteCategory.congr_hom (L.fac s ⟨i⟩) x
  have hc : @Continuous (ℕ → Bool) (ℕ → Bool) _ ⊥ f := (L.lift s).hom.continuous
  rw [hf] at hc
  apply hn
  exact discreteTopology_iff_isOpen_singleton.mpr fun x =>
    (@continuous_def _ _ _ ⊥ id).mp hc {x} trivial
