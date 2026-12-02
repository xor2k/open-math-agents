import OMAStatements.S_mo_264814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  have himg : ((Finset.range (n + 1)).product (Finset.range (n + 1))).image
      (fun ij : ℕ × ℕ => (a + d * (ij.1 : ℤ)) + (a + d * (ij.2 : ℤ))) =
      (Finset.range (2 * n + 1)).image (fun k : ℕ => 2 * a + d * (k : ℤ)) := by
    ext x
    simp only [Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      refine ⟨i + j, by omega, ?_⟩
      push_cast
      ring
    · rintro ⟨k, hk, rfl⟩
      by_cases hkn : k ≤ n
      · refine ⟨k, 0, ⟨by omega, by omega⟩, ?_⟩
        push_cast
        ring
      · refine ⟨n, k - n, ⟨by omega, by omega⟩, ?_⟩
        have : ((n : ℤ) + ((k - n : ℕ) : ℤ)) = (k : ℤ) := by
          omega
        linear_combination d * this
  rw [himg, Finset.card_image_of_injective]
  · exact Finset.card_range (2 * n + 1)
  · intro x y hxy
    have h1 : d * (x : ℤ) = d * (y : ℤ) := by linarith
    have h2 : (x : ℤ) = (y : ℤ) := mul_left_cancel₀ (ne_of_gt hd) h1
    exact Int.ofNat.inj h2
