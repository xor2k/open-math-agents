import OMAStatements.S_mo_416486
import Mathlib

namespace OMA.P_mo_416486

open OMA.S_mo_416486

end OMA.P_mo_416486

open OMA.P_mo_416486 OMA.S_mo_416486 in
theorem OMA.solution : type_of% @OMA.S_mo_416486.main := by
  intro r k m p z z₁ z₂ z₃ c w i
  have hκ : ((k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h12 h23 h31
    have d1 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h12
    have d2 : z₂ - z₃ ≠ 0 := sub_ne_zero.mpr h23
    have d3 : z₃ - z₁ ≠ 0 := sub_ne_zero.mpr h31
    field_simp [d1, d2, d3]; ring
  · intro h12
    have d1 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h12
    have d2 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h12.symm
    constructor
    · have h := (((hasDerivAt_id z₁).sub_const z₂).inv d1).const_mul c
      refine h.congr_deriv ?_; simp only [id_eq]; field_simp [d1]
    · have h := (((hasDerivAt_id z₂).sub_const z₁).inv d2).const_mul c
      refine h.congr_deriv ?_; simp only [id_eq]; field_simp [d1, d2]; ring
  · intro hne
    have hsum : HasDerivAt (fun x : ℂ => ∑ j : Fin r, ((m j : ℂ) / ((k + 2 : ℕ) : ℂ)) * (x - p j)⁻¹)
        (∑ j : Fin r, -(((m j : ℂ) / ((k + 2 : ℕ) : ℂ)) * ((z - p j) ^ 2)⁻¹)) z := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hd : z - p j ≠ 0 := sub_ne_zero.mpr (hne j)
      have h := (((hasDerivAt_id z).sub_const (p j)).inv hd).const_mul
        ((m j : ℂ) / ((k + 2 : ℕ) : ℂ))
      refine h.congr_deriv ?_; simp only [id_eq]; field_simp [hd]
    have hneg := hsum.neg
    refine hneg.congr_deriv ?_
    simp only [Finset.sum_neg_distrib, neg_neg]
  · unfold kzMonodromy
    rw [← Complex.exp_nat_mul]
    have harg : ((k + 2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((m i : ℂ) / ((k + 2 : ℕ) : ℂ))) =
        (m i : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp [hκ]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  · unfold kzMonodromy
    have hκ' : (2 : ℂ) + (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 + k ≠ 0)
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (((m i + (k + 2 : ℕ) : ℤ) : ℂ) / ((k + 2 : ℕ) : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((m i : ℂ) / ((k + 2 : ℕ) : ℂ)) +
          ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hdiv : ((m i + (k + 2 : ℕ) : ℤ) : ℂ) / ((k + 2 : ℕ) : ℂ) =
          (m i : ℂ) / ((k + 2 : ℕ) : ℂ) + 1 := by
        push_cast
        have hsum : (m i : ℂ) / ((k : ℂ) + 2) + ((k : ℂ) + 2) / ((k : ℂ) + 2) =
            ((m i : ℂ) + ((k : ℂ) + 2)) / ((k : ℂ) + 2) := (add_div _ _ _).symm
        rw [← hsum, div_self (by rwa [add_comm] at hκ')]
      rw [hdiv]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro hzero
    unfold kzMonodromy
    rw [← Complex.exp_sum]
    have hsum : (∑ j : Fin r, 2 * (Real.pi : ℂ) * Complex.I * ((m j : ℂ) / ((k + 2 : ℕ) : ℂ))) = 0 := by
      rw [← Finset.mul_sum, ← Finset.sum_div]
      have hz : (∑ j : Fin r, (m j : ℂ)) = 0 := by exact_mod_cast hzero
      rw [hz, zero_div, mul_zero]
    rw [hsum, Complex.exp_zero]
  · unfold kzWeight
    have hk2 : (k : ℚ) + 2 ≠ 0 := by positivity
    field_simp [hk2]; ring
