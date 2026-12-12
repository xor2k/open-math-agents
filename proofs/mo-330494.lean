import OMAStatements.S_mo_330494
import Mathlib

open OMA.S_mo_330494

theorem OMA.solution : type_of% @OMA.S_mo_330494.main := by
  intro Γ _ _ V _ _ ρ Δ hΔ
  have avg (v : V) :
      groupAverage ρ v = (Fintype.card Γ : ℝ)⁻¹ • ∑ g : Γ, ρ g v := by
    rw [groupAverage, LinearMap.smul_apply, LinearMap.sum_apply]
  have inv (v : V) : groupAverage ρ v ∈ invariantSubspace ρ := by
    intro g
    rw [avg, map_smul, map_sum]
    congr 1
    exact Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ fun k => by
      rw [map_mul, Module.End.mul_apply]
  have fixed (v : V) (hv : v ∈ invariantSubspace ρ) : groupAverage ρ v = v := by
    change ∀ g : Γ, ρ g v = v at hv
    have hc : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp only [avg, hv, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hc]
  have comm (v : V) : Δ (groupAverage ρ v) = groupAverage ρ (Δ v) := by
    rw [avg, avg, map_smul, map_sum]
    exact congrArg ((Fintype.card Γ : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun g _ =>
      DFunLike.congr_fun (hΔ g) v)
  refine ⟨inv, fixed, comm, ?_, ?_⟩
  · intro lam
    constructor
    · rintro ⟨h, hi, hn, he⟩
      exact ⟨h, he, by rwa [fixed h hi]⟩
    · rintro ⟨h, he, hn⟩
      refine ⟨groupAverage ρ h, inv h, hn, ?_⟩
      rw [comm, ← map_smul, ← map_add, he, map_zero]
  · rintro hs lam ⟨h, _, hn, he⟩
    exact hs lam ⟨h, hn, he⟩
