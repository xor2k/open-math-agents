import OMAStatements.S_mo_158415
import Mathlib

open scoped BigOperators RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_158415.main := by
  intro L W ι _ _ _ _ _ _ _
  intro B hB hInv b ρ hρ H
  have hsq : ∀ (x : L) (u v : W), ⟪(ρ x).comp (ρ x) u, v⟫ = -⟪ρ x u, ρ x v⟫ := by
    intro x u v
    simp only [LinearMap.comp_apply]
    rw [hρ x (ρ x u) v, real_inner_comm]
  have hH : ∀ u v : W, ⟪H u, v⟫ = -∑ i, ⟪ρ (b i) u, ρ (b i) v⟫ := by
    intro u v
    simp only [H, LinearMap.sum_apply, sum_inner, hsq, Finset.sum_neg_distrib]
  have hself : ∀ u : W, ⟪H u, u⟫ = -∑ i, ‖ρ (b i) u‖ ^ 2 := by
    intro u
    rw [hH]; simp [real_inner_self_eq_norm_sq]
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    rw [hH, real_inner_comm, hH]
    congr 1; apply Finset.sum_congr rfl; intro i _; exact real_inner_comm _ _
  · intro μ w hw hμ
    have h1 := hself w
    rw [hμ, inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have hpos : 0 < ‖w‖ ^ 2 := by positivity
    have hs : 0 ≤ ∑ i, ‖ρ (b i) w‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
    simp only [conj_trivial] at h1
    constructor
    · field_simp; linarith
    · by_contra hc; push_neg at hc; nlinarith
  · intro w
    constructor
    · intro hw x
      have h1 := hself w
      rw [hw, inner_zero_left] at h1
      have hs : ∀ i ∈ Finset.univ, ‖ρ (b i) w‖ ^ 2 = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (by positivity : 0 ≤ ‖ρ (b i) w‖ ^ 2))).1 (by linarith)
        exact this
      have hb : ∀ i, ρ (b i) w = 0 := fun i => by
        have := hs i (Finset.mem_univ _)
        simpa using this
      have e := b.sum_repr x
      calc ρ x w = ρ (∑ i, b.repr x i • b i) w := by rw [e]
        _ = 0 := by
          rw [map_sum, LinearMap.sum_apply]
          apply Finset.sum_eq_zero; intro i _
          rw [map_smul, LinearMap.smul_apply, hb i, smul_zero]
    · intro hw
      simp only [H, LinearMap.sum_apply, LinearMap.comp_apply, hw, map_zero, Finset.sum_const_zero]
