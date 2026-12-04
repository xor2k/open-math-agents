import OMAStatements.S_mo_407050
import Mathlib

open OMA.S_mo_407050

theorem OMA.solution : type_of% @OMA.S_mo_407050.main := by
  classical
  refine ⟨isCompact_univ, ?_, ?_, ?_⟩
  · intro ε hε
    simp [hε]
  · have e : Sections ≃ₗ[ℂ] Fiber :=
      { toFun := fun f => f ()
        invFun := fun v _ => v
        left_inv := by
          intro f
          funext u
          cases u
          rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hFiber : Module.finrank ℂ Fiber = 2 := by
      change Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2
      first
      | simp
      | rw [(WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).finrank_eq]
        simp
    rw [dirac, LinearMap.ker_zero, (Submodule.topEquiv : (⊤ : Submodule ℂ Sections) ≃ₗ[ℂ] Sections).finrank_eq,
      e.finrank_eq, hFiber]
    decide
  · rintro ⟨f, -, hn, hf⟩
    have hz : f = 0 := by
      funext u
      cases u
      exact hf
    simp [hz] at hn
