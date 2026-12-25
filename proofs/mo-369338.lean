import OMAStatements.S_mo_369338
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369338.main := by
  refine ⟨?_, fun k N hk ↦ by rw [show N - (N - k) = k by omega, mul_comm], fun v r ↦ ?_⟩
  · intro K M Q _ _ _ _ _ _ _ q hq
    have hrk : Module.finrank K (LinearMap.ker q) + Module.finrank K Q = Module.finrank K M := by
      have h := LinearMap.finrank_range_add_finrank_ker q
      rw [LinearMap.range_eq_top.mpr hq, finrank_top] at h
      omega
    have hle : Module.finrank K Q ≤ Module.finrank K M := by omega
    let eQ : (M ⧸ LinearMap.ker q) ≃ₗ[K] Q := q.quotKerEquivOfSurjective hq
    let bQ := Module.finBasis K Q
    let s : Q →ₗ[K] M := bQ.constr K fun i ↦ (hq (bQ i)).choose
    have hqs : ∀ y : Q, q (s y) = y := by
      have hcomp : q.comp s = LinearMap.id := bQ.ext fun i ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, s, Module.Basis.constr_basis]
        exact (hq (bQ i)).choose_spec
      exact fun y ↦ congrArg (fun g : Q →ₗ[K] Q ↦ g y) hcomp
    let eProd : M ≃ₗ[K] LinearMap.ker q × Q :=
      { toFun := fun m ↦ (⟨m - s (q m), by change q (m - s (q m)) = 0; rw [map_sub, hqs, sub_self]⟩, q m)
        invFun := fun p ↦ p.1.1 + s p.2
        left_inv := fun m ↦ by change (m - s (q m)) + s (q m) = m; abel
        right_inv := fun ⟨⟨k, hk⟩, y⟩ ↦ by
          have hk0 : q k = 0 := hk
          have hqsum : q (k + s y) = y := by rw [map_add, hk0, hqs, zero_add]
          apply Prod.ext
          · apply Subtype.ext; change (k + s y) - s (q (k + s y)) = k; rw [hqsum]; abel
          · exact hqsum
        map_add' := fun m₁ m₂ ↦ by
          apply Prod.ext
          · apply Subtype.ext; change (m₁ + m₂) - s (q (m₁ + m₂)) = (m₁ - s (q m₁)) + (m₂ - s (q m₂)); simp only [map_add]; abel
          · exact map_add q m₁ m₂
        map_smul' := fun r m ↦ by
          apply Prod.ext
          · apply Subtype.ext; change (r • m) - s (q (r • m)) = r • (m - s (q m)); simp only [map_smul, smul_sub]
          · exact map_smul q r m }
    exact ⟨hrk, hle, ⟨eQ⟩, ⟨eProd⟩⟩
  · induction r with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show v + (k + 1) + 1 = (v + k + 1) + 1 by omega,
        Nat.choose_succ_succ, show v + (k + 1) = v + k + 1 by omega]
