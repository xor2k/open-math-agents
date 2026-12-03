import OMAStatements.S_mo_486195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h x y
  have h6 : ∀ z : R, 6 * z = 0 := by
    intro z
    have h2z := h (2 * z)
    have h8 : (2 * z) ^ 3 = 8 * z ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul]
      noncomm_ring
    rw [h8, h z] at h2z
    have : 6 * z = 8 * z - 2 * z := by noncomm_ring
    rw [this, h2z, sub_self]
  have h3sq : ∀ z : R, 3 * (z ^ 2 + z) = 0 := by
    intro z
    have hz1 := h (z + 1)
    have hexp : (z + 1) ^ 3 = z ^ 3 + 3 * z ^ 2 + 3 * z + 1 := by
      simp only [pow_succ, pow_zero, one_mul]
      noncomm_ring
    rw [hexp, h z] at hz1
    have : 3 * (z ^ 2 + z) = (z + 3 * z ^ 2 + 3 * z + 1) - (z + 1) := by noncomm_ring
    rw [this, hz1, sub_self]
  have h3anti : 3 * (x * y + y * x) = 0 := by
    have hxy := h3sq (x + y)
    have hx := h3sq x
    have hy := h3sq y
    have : 3 * (x * y + y * x) =
        3 * ((x + y) ^ 2 + (x + y)) - 3 * (x ^ 2 + x) - 3 * (y ^ 2 + y) := by
      simp only [pow_succ, pow_zero, one_mul]
      noncomm_ring
    rw [this, hxy, hx, hy, sub_self, sub_self]
  have h3comm : 3 * (x * y - y * x) = 0 := by
    have h6yx := h6 (y * x)
    have : 3 * (x * y - y * x) = 3 * (x * y + y * x) - 6 * (y * x) := by
      noncomm_ring
    rw [this, h3anti, h6yx, sub_self]
  have h2sum : 2 * (x ^ 2 * y + x * y * x + y * x ^ 2) = 0 := by
    have hp := h (x + y)
    have hm := h (x - y)
    have hexp : (x + y) ^ 3 - (x - y) ^ 3 =
        2 * (x ^ 2 * y + x * y * x + y * x ^ 2) + 2 * y ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul]
      noncomm_ring
    rw [hp, hm, h y] at hexp
    have hsub : x + y - (x - y) = 2 * y := by noncomm_ring
    have : 2 * (x ^ 2 * y + x * y * x + y * x ^ 2) =
        (2 * (x ^ 2 * y + x * y * x + y * x ^ 2) + 2 * y) - 2 * y := by noncomm_ring
    rw [this, ← hexp, hsub, sub_self]
  have h2comm : 2 * (x * y - y * x) = 0 := by
    have hL : 2 * (x * y + x ^ 2 * y * x + x * y * x ^ 2) = 0 := by
      have := congrArg (x * ·) h2sum
      simp only [mul_zero] at this
      have hre : 2 * (x * y + x ^ 2 * y * x + x * y * x ^ 2) =
          x * (2 * (x ^ 2 * y + x * y * x + y * x ^ 2)) := by
        have hx3 := h x
        calc 2 * (x * y + x ^ 2 * y * x + x * y * x ^ 2)
            = 2 * (x ^ 3 * y + x ^ 2 * y * x + x * y * x ^ 2) := by rw [hx3]
          _ = x * (2 * (x ^ 2 * y + x * y * x + y * x ^ 2)) := by
              simp only [pow_succ, pow_zero, one_mul]
              noncomm_ring
      rw [hre, this]
    have hR : 2 * (x ^ 2 * y * x + x * y * x ^ 2 + y * x) = 0 := by
      have := congrArg (· * x) h2sum
      simp only [zero_mul] at this
      have hre : 2 * (x ^ 2 * y * x + x * y * x ^ 2 + y * x) =
          (2 * (x ^ 2 * y + x * y * x + y * x ^ 2)) * x := by
        have hx3 := h x
        calc 2 * (x ^ 2 * y * x + x * y * x ^ 2 + y * x)
            = 2 * (x ^ 2 * y * x + x * y * x ^ 2 + y * x ^ 3) := by rw [hx3]
          _ = (2 * (x ^ 2 * y + x * y * x + y * x ^ 2)) * x := by
              simp only [pow_succ, pow_zero, one_mul]
              noncomm_ring
      rw [hre, this]
    have : 2 * (x * y - y * x) =
        2 * (x * y + x ^ 2 * y * x + x * y * x ^ 2) -
        2 * (x ^ 2 * y * x + x * y * x ^ 2 + y * x) := by noncomm_ring
    rw [this, hL, hR, sub_self]
  have hsub : x * y - y * x = 3 * (x * y - y * x) - 2 * (x * y - y * x) := by
    noncomm_ring
  rw [h3comm, h2comm, sub_self] at hsub
  exact sub_eq_zero.mp hsub
