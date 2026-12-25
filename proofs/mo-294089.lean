import OMAStatements.S_mo_294089
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294089.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k K V G _ _ _ _ _ _ _ ρ
    refine ⟨?_, ?_, ?_⟩
    · rw [map_one]; exact LinearMap.baseChange_id
    · intro g h; rw [map_mul]; exact LinearMap.baseChange_comp (A := K) (ρ h) (ρ g)
    · let b := Module.finBasis k V
      rw [Module.finrank_eq_card_basis (b.baseChange K), Module.finrank_eq_card_basis b]; simp
  · intro K V G _ _ _ _ ρ χ p q
    refine ⟨?_, ?_, ?_⟩
    · ext v; simp [map_one]
    · intro g h
      ext v
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_mul, mul_zpow, Units.val_mul,
        map_smul, smul_smul, Module.End.mul_apply]
      ring_nf
    · intro g
      ext v
      simp only [LinearMap.smul_apply, smul_smul, zpow_add, Units.val_mul]
      rw [mul_comm]
  · intro K V W G _ _ _ _ _ _ ρ σ e heq v
    constructor
    · intro hv g; rw [← heq g v, hv g]
    · intro hw g; apply e.injective; rw [heq g v, hw g]
