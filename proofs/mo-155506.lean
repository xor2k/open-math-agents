import OMAStatements.S_mo_155506
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155506.main) := by
  intro h
  unfold OMA.S_mo_155506.x₁ OMA.S_mo_155506.x₂ at h
  rw [mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at h
  have hc : OMA.S_mo_155506.y₁ * OMA.S_mo_155506.y₂ = OMA.S_mo_155506.y₂ * OMA.S_mo_155506.y₁ := by
    ext m
    simp only [Equiv.Perm.mul_apply, OMA.S_mo_155506.y₁, OMA.S_mo_155506.y₂, Equiv.coe_fn_mk]
    split_ifs <;> omega
  have hne : OMA.S_mo_155506.y₁ * OMA.S_mo_155506.s₁ ≠ OMA.S_mo_155506.s₁ * OMA.S_mo_155506.y₁ := by
    intro e
    have := congrArg (fun p : Equiv.Perm ℤ => p 0) e
    simp [OMA.S_mo_155506.y₁, OMA.S_mo_155506.s₁] at this
  rw [hc] at h
  have h2 := add_left_cancel h
  apply hne
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply] at h2
  exact (MonoidAlgebra.single_left_injective (one_ne_zero : (1:ℚ) ≠ 0)) h2
