import OMAStatements.S_mo_435869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435869.main := by
  constructor
  · intro K V G _ _ _ _ _ ρ W hinv hbot htop
    let step : G → ((V ⧸ W) →ₗ[K] (V ⧸ W)) := fun g ↦
      W.liftQ (W.mkQ.comp (ρ g)) (fun w hw ↦ by
        change Submodule.Quotient.mk (ρ g w) = 0
        exact (Submodule.Quotient.mk_eq_zero W).mpr (hinv g w hw))
    let ρq : G →* ((V ⧸ W) →ₗ[K] (V ⧸ W)) :=
      { toFun := step
        map_one' := by
          ext v; change Submodule.Quotient.mk (ρ 1 v) = Submodule.Quotient.mk v
          rw [map_one]; rfl
        map_mul' := fun g h ↦ by
          ext v; change Submodule.Quotient.mk (ρ (g * h) v) = Submodule.Quotient.mk (ρ g (ρ h v))
          rw [map_mul]; rfl }
    have hsum : Module.finrank K W + Module.finrank K (V ⧸ W) = Module.finrank K V := by
      rw [add_comm]; exact Submodule.finrank_quotient_add_finrank W
    have hpos : 0 < Module.finrank K W := by
      by_contra h0
      exact hbot (Submodule.finrank_eq_zero.mp (by omega))
    have hlt : Module.finrank K W < Module.finrank K V := by
      have hqpos : 0 < Module.finrank K (V ⧸ W) := by
        by_contra h0
        have hsub : Subsingleton (V ⧸ W) :=
          Module.finrank_zero_iff.mp (show Module.finrank K (V ⧸ W) = 0 by omega)
        apply htop
        rw [eq_top_iff]; intro v _
        exact (Submodule.Quotient.mk_eq_zero W).mp (Subsingleton.elim _ _)
      omega
    exact ⟨⟨ρq, fun g v ↦ rfl⟩, hsum, hpos, hlt⟩
  · intro R _ p q A B D
    exact Matrix.charpoly_fromBlocks_zero₂₁ A B D
