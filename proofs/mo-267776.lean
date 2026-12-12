import OMAStatements.S_mo_267776
import Mathlib

open OMA.S_mo_267776

theorem OMA.solution : type_of% @OMA.S_mo_267776.main := by
  intro G R _ _ _ _ ρ F hF
  have stable : ∀ g : G, ∀ p ∈ Ideal.span F, ρ g p ∈ Ideal.span F := by
    intro g p hp
    induction hp using Submodule.span_induction with
    | mem x hx => exact Ideal.subset_span (hF g x hx)
    | zero => rw [map_zero]; exact (Ideal.span F).zero_mem
    | add x y _ _ hx hy =>
      rw [map_add]
      exact (Ideal.span F).add_mem hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ _ hx
  have invariant : ∀ (p : R) (g : G), ρ g (reynolds ρ p) = reynolds ρ p := by
    intro p g
    unfold reynolds
    rw [map_smul, map_sum]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro h
    change ρ g (ρ h p) = ρ (g * h) p
    rw [map_mul, AlgEquiv.mul_apply]
  have fixed : ∀ p : R, (∀ g : G, ρ g p = p) → reynolds ρ p = p := by
    intro p hp
    have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [reynolds, hp, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]
  refine ⟨stable, invariant, fixed, fun p => fixed _ (invariant p), ?_⟩
  intro p hp
  unfold reynolds
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ ((Ideal.span F).sum_mem fun g _ => stable g p hp)
