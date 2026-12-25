import OMAStatements.S_mo_389391
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389391.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro W M _ _ _ σ Φ hsemi c eig Wfix
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change Φ 0 = c • (0 : M)
      rw [map_zero, smul_zero]
    · intro x hx y hy
      change Φ x = c • x at hx
      change Φ y = c • y at hy
      change Φ (x + y) = c • (x + y)
      rw [map_add, hx, hy, smul_add]
    · intro x hx
      change Φ x = c • x at hx
      change Φ (-x) = c • (-x)
      rw [map_neg, hx, smul_neg]
    · intro w hw z hz
      change σ w = w at hw
      change Φ z = c • z at hz
      change Φ (w • z) = c • (w • z)
      rw [hsemi, hw, hz, smul_comm]
    · intro w z hz hne h
      change Φ z = c • z at hz
      change Φ (w • z) = c • (w • z) at h
      apply hne
      rw [hsemi, hz, smul_smul, smul_smul] at h
      rw [mul_sub, sub_smul, mul_comm c (σ w), h, sub_self]
  · intro R M I _ _ _ S cof uni
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ∀ᶠ v in Filter.cofinite, (0 : M) ∈ S v
      exact Filter.Eventually.of_forall fun v => (S v).zero_mem
    · intro x hx y hy
      change ∀ᶠ v in Filter.cofinite, x ∈ S v at hx
      change ∀ᶠ v in Filter.cofinite, y ∈ S v at hy
      change ∀ᶠ v in Filter.cofinite, x + y ∈ S v
      exact (hx.and hy).mono fun v h => (S v).add_mem h.1 h.2
    · intro x hx
      change ∀ᶠ v in Filter.cofinite, x ∈ S v at hx
      change ∀ᶠ v in Filter.cofinite, -x ∈ S v
      exact hx.mono fun v h => (S v).neg_mem h
    · intro r x hx
      change ∀ᶠ v in Filter.cofinite, x ∈ S v at hx
      change ∀ᶠ v in Filter.cofinite, r • x ∈ S v
      exact hx.mono fun v h => (S v).smul_mem r h
    · intro _ x hx
      change ∀ᶠ v in Filter.cofinite, x ∈ S v at hx
      change ∃ v : I, x ∈ S v
      exact hx.exists
  · refine ⟨fun b => if b then LinearMap.ker (LinearMap.fst ℤ ℤ ℤ)
      else LinearMap.ker (LinearMap.snd ℤ ℤ ℤ), (1, 0), (0, 1), ?_, ?_, ?_⟩
    · simp
    · simp
    · rintro ⟨b, hb⟩
      cases b <;> simp at hb
