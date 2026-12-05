import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2
import Mathlib

open OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2.H2 := by
  intro I _ _ S hS
  have hq (x : I → ℝ) : S.mkQ x = 0 ↔ x ∈ S := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let v (i : I) := S.mkQ (Pi.single i (1 : ℝ))
  have hv : ∀ i, v i ≠ 0 := by
    intro i hi
    exact hS i ((hq (Pi.single i 1)).mp hi)
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) v hv
  refine ⟨g.comp S.mkQ, ?_, ?_⟩
  · intro r hr
    change g (S.mkQ r) = 0
    rw [(hq r).mpr hr, map_zero]
  · intro i
    change g (v i) ≠ 0
    exact hg i
