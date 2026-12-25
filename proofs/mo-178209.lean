import OMAStatements.S_mo_178209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_178209.main := by
  intro E _ σ a b hσ ha hha hb hhb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    constructor
    · intro h
      have h1 := h 1 1
      simp only [mul_one, map_one] at h1
      exact mul_left_cancel₀ ha (by linear_combination h1)
    · intro hu x y
      rw [map_mul]
      calc a * (u * x) * (σ u * σ y) = (u * σ u) * (a * x * σ y) := by ring
        _ = a * x * σ y := by rw [hu, one_mul]
  · intro u
    constructor
    · intro h
      have h1 := h 1 1
      simp only [mul_one, map_one] at h1
      exact mul_left_cancel₀ hb (by linear_combination h1)
    · intro hu x y
      rw [map_mul]
      calc b * (u * x) * (σ u * σ y) = (u * σ u) * (b * x * σ y) := by ring
        _ = b * x * σ y := by rw [hu, one_mul]
  · rw [map_mul, hha, hhb]; ring
  · simp [map_one]
  · intro u v hu hv
    constructor
    · rw [map_mul]
      calc u * v * (σ u * σ v) = (u * σ u) * (v * σ v) := by ring
        _ = 1 := by rw [hu, hv, mul_one]
    · rw [map_inv₀, ← mul_inv, hu, inv_one]
  · intro t ht
    have hσt : σ t ≠ 0 := fun h0 ↦ ht (by simpa [hσ t] using congrArg σ h0)
    rw [map_mul, map_inv₀, hσ t]
    field_simp [ht, hσt]
