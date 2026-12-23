import OMAStatements.S_mo_14923
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_14923.main := by
  intro k _ p _ _
  have hp : p.Prime := Fact.out
  have key : ∀ g : k[X], OMA.S_mo_14923.Stable (Ideal.span {g}) ↔
      ∀ n, g.coeff n ≠ 0 → p ∣ n := by
    intro g
    constructor
    · intro h n hn
      have h1 := Ideal.mem_span_singleton.mp (h g (Ideal.mem_span_singleton_self g))
      have h2 : derivative g = 0 := by
        by_contra hne
        have hg : g ≠ 0 := by
          rintro rfl
          simp at hn
        exact absurd (degree_le_of_dvd h1 hne) (not_le.mpr (degree_derivative_lt hg))
      cases n with
      | zero => exact dvd_zero p
      | succ m =>
        have h3 : (derivative g).coeff m = 0 := by rw [h2, coeff_zero]
        rw [coeff_derivative] at h3
        have h4 := (mul_eq_zero.mp h3).resolve_left hn
        exact (CharP.cast_eq_zero_iff k p (m + 1)).mp (by push_cast; exact h4)
    · intro h f hf
      have h2 : derivative g = 0 := by
        ext m
        rw [coeff_derivative, coeff_zero]
        by_cases hm : g.coeff (m + 1) = 0
        · rw [hm, zero_mul]
        · have h4 := (CharP.cast_eq_zero_iff k p (m + 1)).mpr (h _ hm)
          push_cast at h4
          rw [h4, mul_zero]
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [derivative_mul, h2, zero_mul, zero_add]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  have full : ∀ I : Ideal k[X], OMA.S_mo_14923.FullStable I → I = ⊥ ∨ I = ⊤ := by
    intro I h
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      have h1 := h f hf f.natDegree
      rw [hasseDeriv_natDegree_eq_C] at h1
      exact Ideal.eq_top_of_isUnit_mem I h1
        (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf0)))
  refine ⟨key, full, ?_, ?_⟩
  · refine (key _).mpr ?_
    intro n hn
    rw [coeff_X_pow] at hn
    by_cases h : n = p
    · rw [h]
    · simp [h] at hn
  · intro h
    rcases full _ h with h | h
    · rw [Ideal.span_singleton_eq_bot] at h
      exact pow_ne_zero p X_ne_zero h
    · rw [Ideal.span_singleton_eq_top] at h
      exact not_isUnit_X ((isUnit_pow_iff hp.ne_zero).mp h)
