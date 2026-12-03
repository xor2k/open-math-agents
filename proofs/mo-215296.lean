import OMAStatements.S_mo_215296
import Mathlib

private lemma pos_quad {t x y : ℝ} (ht : t ^ 2 < 1) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 + 2 * t * x * y + y ^ 2 := by
  have h_eq : x ^ 2 + 2 * t * x * y + y ^ 2 = (x + t * y) ^ 2 + (1 - t ^ 2) * y ^ 2 := by ring
  rw [h_eq]
  rcases eq_or_ne y 0 with rfl | hy
  · rcases hxy with hx | hy0
    · simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_pos_of_ne_zero hx
    · exact absurd rfl hy0
  · have h1 : 0 ≤ (x + t * y) ^ 2 := sq_nonneg _
    have h2 : 0 < (1 - t ^ 2) * y ^ 2 := mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hy)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r hr0 hr1
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hnr2 : (-r) ^ 2 < 1 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun x y hxy => pos_quad hr2 hxy
  · intro x y hxy
    have h_eq : x ^ 2 - 2 * r * x * y + y ^ 2 = x ^ 2 + 2 * (-r) * x * y + y ^ 2 := by ring
    rw [h_eq]
    exact pos_quad hnr2 hxy
  · intro h
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    simp [OMA.S_mo_215296.R] at h01
    linarith
  · simp only [OMA.S_mo_215296.D]
    congr 1
    ring_nf
