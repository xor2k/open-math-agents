import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1.H2 := by
  intro A N
  classical
  have h : ((id (@Finset.filter ℕ (· ∈ (A : Set ℕ)) (fun x ↦ Classical.propDecidable _) (Finset.Icc 1 N)) : Finset ℕ) : Set ℕ) = A ∩ Set.Icc 1 N := by
    ext x
    simp only [id, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc]
    tauto
  rw [← h, Set.ncard_coe_finset]
