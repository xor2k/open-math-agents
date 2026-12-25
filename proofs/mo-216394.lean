import OMAStatements.S_mo_216394
import Mathlib

namespace OMA_Helpers

theorem sg_add {U : Type} [CommGroup U] (s : U) (hs : s * s = 1) (a b : ZMod 2) :
    s ^ a.val * s ^ b.val = s ^ (a + b).val := by
  have key : ∀ a b : ZMod 2, a.val + b.val = (a + b).val ∨ a.val + b.val = (a + b).val + 2 := by
    decide
  rw [← pow_add]
  rcases key a b with h | h
  · rw [h]
  · rw [h, pow_add, pow_two, hs, mul_one]

theorem sg_inv {U : Type} [CommGroup U] (s : U) (hs : s * s = 1) (a : ZMod 2) :
    (s ^ a.val)⁻¹ = s ^ a.val := by
  rw [inv_eq_iff_mul_eq_one, ← mul_pow, hs, one_pow]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_216394.main := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  refine ⟨?_, ?_⟩
  · intro G U _ _ s hs n hn d3 f
    refine ⟨?_, ?_, ?_⟩
    · intro g h k l m
      simp only [f, sg_inv s hs, sg_add s hs]
      have e : n h k * n l m + n (g * h) k * n l m + n g (h * k) * n l m + n g h * n (k * l) m +
          n g h * n k (l * m) + n g h * n k l = 0 := by
        linear_combination n l m * hn g h k + n g h * hn k l m - n g h * n l m * h2
      rw [e]
      simp
    · intro ν ω hν
      have hm : ∀ g h k l, d3 (fun a b c => ν a b c * ω a b c) g h k l
          = d3 ν g h k l * d3 ω g h k l := by
        intro g h k l
        simp only [d3, mul_inv]
        ac_rfl
      simp only [hm, hν, mul_eq_left]
    · intro b hb g h k l
      simp only [d3, f, sg_inv s hs, sg_add s hs]
      congr 2
      linear_combination b g * hn h k l - n k l * hb g h - b g * n k l * h2
  · have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    intro g h k l
    rcases hc g with rfl | rfl <;> rcases hc h with rfl | rfl <;>
      rcases hc k with rfl | rfl <;> rcases hc l with rfl | rfl <;>
      simp [hv0, hv1, h11]
