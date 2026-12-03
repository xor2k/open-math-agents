import OMAStatements.S_mo_403787
import Mathlib

namespace OMA.S_mo_403787

open MvPolynomial in
lemma lemA (n : ℕ) (p q : MvPolynomial (Fin n) ℂ) (h : p ^ 2 + q ^ 2 = 1) :
    ∃ a b : ℂ, p = C a ∧ q = C b := by
  have hu : IsUnit (p + C Complex.I * q) := by
    refine IsUnit.of_mul_eq_one (p - C Complex.I * q) ?_
    have : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
      rw [← C_pow]; simp
    calc (p + C Complex.I * q) * (p - C Complex.I * q)
        = p ^ 2 - (C Complex.I) ^ 2 * q ^ 2 := by ring
      _ = 1 := by rw [this]; linear_combination h
  have hv : IsUnit (p - C Complex.I * q) := by
    refine IsUnit.of_mul_eq_one (p + C Complex.I * q) ?_
    have : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
      rw [← C_pow]; simp
    calc (p - C Complex.I * q) * (p + C Complex.I * q)
        = p ^ 2 - (C Complex.I) ^ 2 * q ^ 2 := by ring
      _ = 1 := by rw [this]; linear_combination h
  rw [isUnit_iff_eq_C_of_isReduced] at hu hv
  obtain ⟨r, -, hr⟩ := hu
  obtain ⟨s, -, hs⟩ := hv
  have div : ∀ (x : MvPolynomial (Fin n) ℂ) (k y : ℂ), k ≠ 0 → x * C k = C y → x = C (y / k) := by
    intro x k y hk hx
    have : x = x * C (k * k⁻¹) := by rw [mul_inv_cancel₀ hk]; simp
    rw [this, C_mul, ← mul_assoc, hx, ← C_mul]
    simp [div_eq_mul_inv]
  refine ⟨(r + s) / 2, (r - s) / (2 * Complex.I), ?_, ?_⟩
  · apply div p 2 (r + s) (by norm_num)
    rw [C_add, ← hr, ← hs]
    have : (C 2 : MvPolynomial (Fin n) ℂ) = 2 := map_ofNat C 2
    rw [this]; ring
  · apply div q (2 * Complex.I) (r - s) (by simp)
    rw [C_sub, ← hr, ← hs, C_mul]
    have : (C 2 : MvPolynomial (Fin n) ℂ) = 2 := map_ofNat C 2
    rw [this]; ring

open MvPolynomial in
lemma constC (n : ℕ) (p : MvPolynomial (Fin n) ℂ) (a : ℂ) (h : p = C a) : p = C (p.coeff 0) := by
  rw [h]; simp

open MvPolynomial in
lemma constR (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (a : ℂ)
    (h : MvPolynomial.map (algebraMap ℝ ℂ) p = C a) : p = C (p.coeff 0) := by
  ext m
  have h1 := congrArg (MvPolynomial.coeff m) h
  have h0 := congrArg (MvPolynomial.coeff 0) h
  rw [MvPolynomial.coeff_map] at h1 h0
  rw [MvPolynomial.coeff_C] at h1 h0
  rw [MvPolynomial.coeff_C]
  by_cases hm : (0 : Fin n →₀ ℕ) = m
  · subst hm; simp
  · have : (algebraMap ℝ ℂ) (p.coeff m) = 0 := by simpa [hm, Ne.symm hm] using h1
    have h2 : p.coeff m = 0 := by simpa using this
    simp [hm, h2]

theorem sol : (∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℂ), p ^ 2 + q ^ 2 = 1 →
        p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0)) ∧
      (∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℝ), p ^ 2 + q ^ 2 = 1 →
        p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0)) := by
  constructor
  · intro n p q h
    obtain ⟨a, b, ha, hb⟩ := lemA n p q h
    exact ⟨constC n p a ha, constC n q b hb⟩
  · intro n p q h
    have h' : (MvPolynomial.map (algebraMap ℝ ℂ) p) ^ 2 + (MvPolynomial.map (algebraMap ℝ ℂ) q) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, h, map_one]
    obtain ⟨a, b, ha, hb⟩ := lemA n _ _ h'
    exact ⟨constR n p a ha, constR n q b hb⟩

end OMA.S_mo_403787

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := OMA.S_mo_403787.sol
