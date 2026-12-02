import OMAStatements.S_mo_472713
import Mathlib
open Polynomial
namespace H
lemma cube {K : Type} [Field K] (b c : K) : (X^2 + C b * X + C c : K[X])^3 =
  X^6 + C (3*b) * X^5 + C (3*b^2+3*c) * X^4 + C (b^3 + 6*b*c) * X^3 + C (3*b^2*c+3*c^2) * X^2 + C (3*b*c^2) * X + C (c^3) := by
  simp only [C_mul, C_add, C_pow, C_ofNat]; ring
lemma form {K : Type} [Field K] (g : K[X]) (hm : g.Monic) (hd : g.natDegree = 2) :
    g = X^2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  ext n
  rcases n with _|_|_|n
  · simp
  · simp [coeff_X]
  · simp [coeff_X]; have := hm.coeff_natDegree; rw [hd] at this; exact this
  · simp [coeff_X, coeff_X_pow]
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
lemma key {K : Type} [Field K] (p : K[X]) (b c : K) :
    (p - (X^2 + C b * X + C c)^3).natDegree ≤ 3 ↔
    (∀ n, 6 < n → p.coeff n = 0) ∧ p.coeff 6 = 1 ∧ p.coeff 5 = 3*b ∧ p.coeff 4 = 3*b^2+3*c := by
  rw [cube, natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h
    refine ⟨fun n hn => ?_, ?_, ?_, ?_⟩
    · have := h n (by exact_mod_cast (by omega : 3 < n)); simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
      simpa [show n ≠ 6 by omega, show n ≠ 5 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega] using this
    all_goals first
      | (have := h 6 (by norm_num); simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this; norm_num at this; linear_combination this)
      | (have := h 5 (by norm_num); simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this; norm_num at this; linear_combination this)
      | (have := h 4 (by norm_num); simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this; norm_num at this; linear_combination this)
  · rintro ⟨h1, h6, h5, h4⟩ n hn
    have hn' : 3 < n := by exact_mod_cast hn
    rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ 6 < n by omega) with rfl|rfl|rfl|h
    · simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C]; norm_num [h4]
    · simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C]; norm_num [h5]
    · simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C]; norm_num [h6]
    · simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C]
      simp [h1 n h, show n ≠ 6 by omega, show n ≠ 5 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega]
end H
theorem OMA.solution : type_of% @OMA.S_mo_472713.main := by
  intro K _ _ p hm hd
  have hp : (∀ n, 6 < n → p.coeff n = 0) ∧ p.coeff 6 = 1 := ⟨fun n hn => coeff_eq_zero_of_natDegree_lt (by omega), by rw [← hd]; exact hm.coeff_natDegree⟩
  set b := p.coeff 5 / 3
  set c := (p.coeff 4 - 3*b^2)/3
  have hg : (X^2 + C b * X + C c : K[X]).natDegree = 2 := by
    compute_degree!
  refine ⟨X^2 + C b * X + C c, ⟨?_, hg, ?_⟩, ?_⟩
  · apply Monic.def.mpr; rw [leadingCoeff, hg]; simp [coeff_X]
  · rw [H.key]; refine ⟨hp.1, hp.2, ?_, ?_⟩ <;> (simp only [b, c]; field_simp; try ring)
  · rintro g ⟨gm, gd, gh⟩
    rw [H.form g gm gd] at gh ⊢
    rw [H.key] at gh
    have e1 : g.coeff 1 = b := by simp only [b]; rw [gh.2.2.1]; field_simp
    have e0 : g.coeff 0 = c := by simp only [c]; rw [gh.2.2.2, ← e1]; field_simp; ring
    rw [e1, e0]
