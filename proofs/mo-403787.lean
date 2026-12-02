import OMAStatements.S_mo_403787
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic.LinearCombination

open MvPolynomial

private theorem complex_pair_constant {n : ℕ} (p q : MvPolynomial (Fin n) ℂ)
    (h : p ^ 2 + q ^ 2 = 1) :
    p = C (p.coeff 0) ∧ q = C (q.coeff 0) := by
  -- adapted from `i_sq` in proofs/Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R1.H2.R1.H1.lean
  have hi : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  -- The two factors are inverse units, so each is a constant polynomial.
  have hprod : (p + C Complex.I * q) * (p - C Complex.I * q) = 1 := by
    calc
      _ = p ^ 2 - (C Complex.I) ^ 2 * q ^ 2 := by ring
      _ = 1 := by simpa [hi] using h
  have hu := (Commute.all _ _).isUnit_mul_iff.mp (hprod.symm ▸ isUnit_one)
  obtain ⟨a, _, ha⟩ := isUnit_iff_eq_C_of_isReduced.mp hu.1
  obtain ⟨b, _, hb⟩ := isUnit_iff_eq_C_of_isReduced.mp hu.2
  have hcoeff (m : Fin n →₀ ℕ) (hm : m ≠ 0) : p.coeff m = 0 ∧ q.coeff m = 0 := by
    have hplus : p.coeff m + Complex.I * q.coeff m = 0 := by
      simpa only [coeff_add, coeff_C_mul, coeff_C_of_ne_zero hm] using congrArg (coeff m) ha
    have hminus : p.coeff m - Complex.I * q.coeff m = 0 := by
      simpa only [coeff_sub, coeff_C_mul, coeff_C_of_ne_zero hm] using congrArg (coeff m) hb
    have hp : p.coeff m = 0 := by
      linear_combination (hplus + hminus) / 2
    exact ⟨hp, (mul_eq_zero.mp (by simpa [hp] using hplus)).resolve_left Complex.I_ne_zero⟩
  constructor
  · ext m
    by_cases hm : m = 0
    · simp [hm]
    · rw [coeff_C_of_ne_zero hm, (hcoeff m hm).1]
  · ext m
    by_cases hm : m = 0
    · simp [hm]
    · rw [coeff_C_of_ne_zero hm, (hcoeff m hm).2]

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  constructor
  · intro n p q h
    exact complex_pair_constant p q h
  · intro n p q h
    -- Extend the coefficients to ℂ and descend along the injective coefficient map.
    let f := MvPolynomial.map (σ := Fin n) Complex.ofRealHom
    have hf : Function.Injective f :=
      MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    have hmap : f p ^ 2 + f q ^ 2 = 1 := by
      simpa only [map_add, map_pow, map_one] using congrArg f h
    obtain ⟨hp, hq⟩ := complex_pair_constant (f p) (f q) hmap
    constructor
    · apply hf
      simpa only [f, coeff_map, map_C] using hp
    · apply hf
      simpa only [f, coeff_map, map_C] using hq
