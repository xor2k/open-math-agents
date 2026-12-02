import OMAStatements.S_mo_505910
import Mathlib

namespace H505910
open OMA.S_mo_505910 MvPowerSeries

lemma d00 : pderiv ℂ 0 x = 1 := pderiv_X_self
lemma d11 : pderiv ℂ 1 y = 1 := pderiv_X_self
lemma d01 : pderiv ℂ 0 y = 0 := pderiv_X_of_ne (by decide)
lemma d10 : pderiv ℂ 1 x = 0 := pderiv_X_of_ne (by decide)

lemma dsq (i : Fin 2) (f : R) : pderiv ℂ i (f ^ 2) = 2 * f * pderiv ℂ i f := by
  rw [pow_two, Derivation.leibniz]; simp only [smul_eq_mul]; ring

lemma dmul (i : Fin 2) (f g : R) : pderiv ℂ i (f * g) = f * pderiv ℂ i g + g * pderiv ℂ i f := by
  rw [Derivation.leibniz]; simp only [smul_eq_mul]

lemma m12 : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
  simp only [minor, dsq, d00, d11, d01, d10]; ring
lemma m13 : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
  simp only [minor, dsq, dmul, d00, d11, d01, d10]; ring
lemma m23 : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
  simp only [minor, dsq, dmul, d00, d11, d01, d10]; ring

lemma J2 : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
  unfold Jac; congr 1; ext p
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all [m12]
  · rintro rfl; exact ⟨0, 1, by decide, by simp [m12]⟩

lemma J3 : Jac ![x ^ 2, y ^ 2, x * y ^ 2] = Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
  unfold Jac; congr 1; ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all [m12, m13, m23]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, by simp [m12]⟩
    · exact ⟨0, 2, by decide, by simp [m13]⟩
    · exact ⟨1, 2, by decide, by simp [m23]⟩

end H505910

open OMA.S_mo_505910 MvPowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  refine ⟨?_, H505910.J2, H505910.J3, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_mono; intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto
    · rw [Ideal.span_le]; intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [H505910.J2, H505910.J3]
    refine lt_of_le_of_ne (Ideal.span_mono (by intro t ht; simp_all)) ?_
    intro h
    have hm : (-2 * y ^ 3 : R) ∈ Ideal.span {4 * x * y} := by
      rw [h]; exact Ideal.subset_span (by simp)
    rw [Ideal.mem_span_singleton'] at hm
    obtain ⟨c, hc⟩ := hm
    have e1 : (4 * x * y : R) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 4 := by
      simp only [x, y, X_def]
      rw [show (4 : R) = monomial 0 4 from by rw [monomial_zero_eq_C_apply, map_ofNat]]
      rw [monomial_mul_monomial, monomial_mul_monomial]; simp
    have e2 : (-2 * y ^ 3 : R) = monomial (Finsupp.single 1 3) (-2) := by
      simp only [y, X_pow_eq]
      rw [show (-2 : R) = monomial 0 (-2) from by rw [monomial_zero_eq_C_apply, map_neg, map_ofNat]]
      rw [monomial_mul_monomial]; simp
    rw [e1, e2] at hc
    have := congrArg (coeff (Finsupp.single 1 3)) hc
    rw [coeff_mul_monomial, if_neg] at this
    · simp at this
    · intro hle
      have := hle 0
      simp at this
