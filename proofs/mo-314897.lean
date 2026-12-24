import OMAStatements.S_mo_314897
import Mathlib

namespace OMA_Helpers

theorem map_eq {O : Type} [CommRing O] (I : Ideal O) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) O) (h : ∀ i j, A i j - B i j ∈ I) :
    A.map (Ideal.Quotient.mk I) = B.map (Ideal.Quotient.mk I) := by
  ext i j
  exact Ideal.Quotient.eq.2 (h i j)

theorem charpoly_congr {O : Type} [CommRing O] (I : Ideal O) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) O) (h : ∀ i j, A i j - B i j ∈ I) (k : ℕ) :
    A.charpoly.coeff k - B.charpoly.coeff k ∈ I := by
  have h1 := congrArg (fun M => M.charpoly.coeff k) (map_eq I A B h)
  simp only [Matrix.charpoly_map, Polynomial.coeff_map] at h1
  exact Ideal.Quotient.eq.1 h1

theorem trace_congr {O : Type} [CommRing O] (I : Ideal O) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) O) (h : ∀ i j, A i j - B i j ∈ I) :
    A.trace - B.trace ∈ I := by
  simp only [Matrix.trace, Matrix.diag, ← Finset.sum_sub_distrib]
  exact I.sum_mem fun i _ => h i i

theorem det_congr {O : Type} [CommRing O] (I : Ideal O) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) O) (h : ∀ i j, A i j - B i j ∈ I) :
    A.det - B.det ∈ I := by
  apply Ideal.Quotient.eq.1
  rw [RingHom.map_det, RingHom.map_det]
  exact congrArg Matrix.det (map_eq I A B h)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_314897.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro O _ I n G _ ρ₁ ρ₂ h
    exact ⟨fun g => OMA_Helpers.trace_congr I _ _ (h g),
      fun g => OMA_Helpers.det_congr I _ _ (h g),
      fun g => OMA_Helpers.charpoly_congr I _ _ (h g),
      fun g => OMA_Helpers.map_eq I _ _ (h g)⟩
  · intro O _ I n A B U h
    have hc : (U.1 * A * U⁻¹.1).charpoly = A.charpoly := by
      rw [Matrix.coe_units_inv]
      exact Matrix.charpoly_units_conj U A
    have ht : (U.1 * A * U⁻¹.1).trace = A.trace := Matrix.trace_units_conj U A
    have hd : (U.1 * A * U⁻¹.1).det = A.det := Matrix.det_units_conj U A
    rw [← hc, ← ht, ← hd]
    exact ⟨OMA_Helpers.charpoly_congr I _ _ h, OMA_Helpers.trace_congr I _ _ h,
      OMA_Helpers.det_congr I _ _ h⟩
  · intro R _ _ a b c d hs hp
    have h : (a - c) * (a - d) = 0 := by linear_combination a * hs - hp
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl ⟨by linear_combination h, by linear_combination hs - h⟩
    · exact Or.inr ⟨by linear_combination h, by linear_combination hs - h⟩
  · intro p _ A B
    have ht : A.trace = B.trace := by simp [A, B, Matrix.trace_fin_two]
    have hd : A.det = B.det := by simp [A, B, Matrix.det_fin_two]
    refine ⟨ht, hd, ?_, ?_⟩
    · rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, ht, hd]
    · intro h
      have := congrFun (congrFun h 0) 1
      simp [A, B] at this
