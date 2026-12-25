import OMAStatements.S_mo_507042
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_507042

lemma rel (n : ℕ) : (X - 1) * qInt n = X ^ n - 1 := by
  unfold qInt
  exact mul_geom_sum X n

lemma X1 : (X - 1 : ℤ[X]) ≠ 0 := by
  simpa using X_sub_C_ne_zero (1 : ℤ)

lemma frob (p : ℕ) (hp : Nat.Prime p) (f : ℤ[X]) :
    C (p : ℤ) ∣ f.comp (X ^ p) - f ^ p := by
  haveI := Fact.mk hp
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h : (f.comp (X ^ p) - f ^ p).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_comp, Polynomial.map_pow, map_X,
      ← expand_eq_comp_X_pow, ZMod.expand_card, sub_self]
  have h2 := congrArg (fun g => coeff g i) h
  simpa only [coeff_map, coeff_zero, eq_intCast] using h2

end OMA_Helpers

open Polynomial OMA.S_mo_507042 in
theorem OMA.solution : type_of% @OMA.S_mo_507042.main := by
  refine ⟨OMA_Helpers.rel, ?_, ?_, OMA_Helpers.frob, ?_⟩
  · intro n
    simp [qInt, eval_finset_sum]
  · intro m n
    apply mul_left_cancel₀ OMA_Helpers.X1
    have h := congrArg (fun g => g.comp (X ^ m : ℤ[X])) (OMA_Helpers.rel n)
    simp only [mul_comp, sub_comp, X_comp, one_comp, pow_comp] at h
    rw [OMA_Helpers.rel, ← mul_assoc, OMA_Helpers.rel, h, pow_mul]
  · intro p hp
    haveI := Fact.mk hp
    have h1 : (X - 1 : (ZMod p)[X]) ≠ 0 := by
      simpa using X_sub_C_ne_zero (1 : ZMod p)
    apply mul_left_cancel₀ h1
    have h := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (OMA_Helpers.rel p)
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
      Polynomial.map_one] at h
    rw [h, ← pow_succ', Nat.sub_add_cancel hp.one_le, sub_pow_char, one_pow]
