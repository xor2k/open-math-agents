import OMAStatements.S_mo_466818
import Mathlib

namespace OMA.S_mo_466818.Aux

lemma key {A : Type} [CommGroup A] (x y : A) (ha : x ^ 2 = 1) (hb : y ^ 3 = 1)
    (hc : (x * y) ^ 7 = 1) : x = 1 ∧ y = 1 := by
  rw [mul_pow] at hc
  have e1 : x ^ 7 = x := by
    calc x ^ 7 = (x ^ 2) ^ 3 * x := by rw [← pow_mul, ← pow_succ]
      _ = x := by rw [ha]; simp
  have e2 : y ^ 7 = y := by
    calc y ^ 7 = (y ^ 3) ^ 2 * y := by rw [← pow_mul, ← pow_succ]
      _ = y := by rw [hb]; simp
  rw [e1, e2] at hc
  have hy : y = x⁻¹ := eq_inv_of_mul_eq_one_right hc
  have h3 : x⁻¹ ^ 3 = x⁻¹ := by
    calc x⁻¹ ^ 3 = (x ^ 2)⁻¹ * x⁻¹ := by rw [← inv_pow]; group
      _ = x⁻¹ := by rw [ha]; simp
  rw [hy, h3] at hb
  have hx : x = 1 := by simpa using hb
  exact ⟨hx, by rw [hy, hx]; simp⟩

end OMA.S_mo_466818.Aux

theorem OMA.solution : type_of% @OMA.S_mo_466818.main := by
  intro A _ f
  have hr : ∀ r ∈ OMA.S_mo_466818.rels, f (PresentedGroup.mk _ r) = 1 := by
    intro r hr
    have : PresentedGroup.mk OMA.S_mo_466818.rels r = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure hr)
    rw [this, map_one]
  have ha : f (PresentedGroup.of 0) ^ 2 = 1 := by
    have := hr (FreeGroup.of 0 ^ 2) (by simp [OMA.S_mo_466818.rels])
    simpa [PresentedGroup.of] using this
  have hb : f (PresentedGroup.of 1) ^ 3 = 1 := by
    have := hr (FreeGroup.of 1 ^ 3) (by simp [OMA.S_mo_466818.rels])
    simpa [PresentedGroup.of] using this
  have hc : (f (PresentedGroup.of 0) * f (PresentedGroup.of 1)) ^ 7 = 1 := by
    have := hr ((FreeGroup.of 0 * FreeGroup.of 1) ^ 7) (by simp [OMA.S_mo_466818.rels])
    simpa [PresentedGroup.of] using this
  obtain ⟨h0, h1⟩ := OMA.S_mo_466818.Aux.key _ _ ha hb hc
  apply PresentedGroup.ext
  intro i
  fin_cases i
  · simpa using h0
  · simpa using h1
