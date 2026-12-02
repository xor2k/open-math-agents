import OMAStatements.S_mo_499443
import Mathlib

namespace OMA.H499443
open OMA.S_mo_499443

lemma deg_le {R : Type} [CommRing R] (r : R) (k : ℕ) : deg r ≤ k ↔ r ^ k = 0 := by
  unfold deg
  split_ifs with h
  · rw [Nat.cast_le]
    constructor
    · intro hk; exact pow_eq_zero_of_le hk (pow_nilpotencyClass h)
    · intro hk; exact Nat.sInf_le hk
  · simp only [top_le_iff, ENat.natCast_ne_top, false_iff]
    intro hk; exact h ⟨k, hk⟩

lemma de_le {R : Type} [CommRing R] (x y : R) (k : ℕ) : de x y ≤ k ↔ (x - y) ^ (k + 1) = 0 := by
  unfold de
  rw [tsub_le_iff_right, ← deg_le]
  norm_cast

lemma de_symm_le {R : Type} [CommRing R] (x y : R) : de x y ≤ de y x := by
  induction h : de y x using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have h := (de_le _ _ _).1 h.le
    rw [de_le]
    have : x - y = -(y - x) := by ring
    rw [this, neg_pow, h, mul_zero]

end OMA.H499443

open OMA.S_mo_499443 OMA.H499443 in
theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  refine ⟨fun x y => ?_, fun x y => le_antisymm (de_symm_le x y) (de_symm_le y x), fun x y z => ?_⟩
  · rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, de_le, zero_add, pow_one,
      sub_eq_zero]
  · induction h1 : de x y using ENat.recTopCoe with
    | top => simp
    | coe m =>
      induction h2 : de y z using ENat.recTopCoe with
      | top => simp
      | coe n =>
        rw [← ENat.natCast_add, de_le]
        have h1 := (de_le _ _ _).1 h1.le
        have h2 := (de_le _ _ _).1 h2.le
        have : x - z = (x - y) + (y - z) := by ring
        rw [this]
        exact (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero h1 h2 (by omega)
