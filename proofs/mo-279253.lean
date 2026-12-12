import OMAStatements.S_mo_279253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279253.main := by
  intro k R G _ _ _ _ _ _ _ h
  refine ⟨fun x => (Fintype.card G : k)⁻¹ • ∑ g : G, g • x, ?_, ?_, ?_, ?_⟩
  · intro x g
    rw [smul_comm g, Finset.smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun t => smul_smul g t x)
  · intro a ha
    simp only [ha, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ h, one_smul]
  · intro x y
    simp only [smul_add, Finset.sum_add_distrib]
  · intro a x ha
    simp only [smul_mul', ha, ← Finset.mul_sum, Algebra.mul_smul_comm]
