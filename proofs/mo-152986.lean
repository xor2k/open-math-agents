import OMAStatements.S_mo_152986

open OMA.S_mo_152986 Polynomial

namespace OMA.S_mo_152986

private lemma drinfeld_nodup {G R : Type*} [Fintype G] [CommRing R] [IsDomain R]
    (φ : G → R) (f : Polynomial R) (h : drinfeldPoly φ = f) (hsep : f.Separable) :
    Function.Injective φ := by
  classical
  rw [← h] at hsep
  intro a b hab
  by_contra hne
  have h1 : (X - C (φ a)) * (X - C (φ b)) ∣ drinfeldPoly φ := by
    unfold drinfeldPoly
    have hmem_a : a ∈ (Finset.univ : Finset G) := Finset.mem_univ a
    have hmem_b : b ∈ (Finset.univ.erase a : Finset G) := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ b⟩
    have := Finset.mul_prod_erase (Finset.univ : Finset G) (fun g => X - C (φ g)) hmem_a
    rw [← this]
    apply mul_dvd_mul_left
    exact Finset.dvd_prod_of_mem (fun g => X - C (φ g)) hmem_b
  rw [hab, ← sq] at h1
  have hsq : IsUnit (X - C (φ b)) := by
    have hsep' := hsep
    unfold Separable at hsep'
    rcases h1 with ⟨q, hq⟩
    have hderiv : derivative (drinfeldPoly φ) =
        2 * (X - C (φ b)) * q + (X - C (φ b)) ^ 2 * derivative q := by
      rw [hq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
      have hC2 : (C (2 : R) : Polynomial R) = 2 := by
        rw [show (2 : R) = 1 + 1 by norm_num, map_add, map_one]; norm_num
      simp only [Nat.cast_ofNat, hC2]
      ring
    have hdvd_f : (X - C (φ b)) ∣ drinfeldPoly φ := by
      rw [hq]; exact ⟨(X - C (φ b)) * q, by ring⟩
    have hdvd_df : (X - C (φ b)) ∣ derivative (drinfeldPoly φ) := by
      rw [hderiv]; exact ⟨2 * q + (X - C (φ b)) * derivative q, by ring⟩
    exact hsep'.isUnit_of_dvd' hdvd_f hdvd_df
  have hdeg : (X - C (φ b)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hsq
  have hdeg1 : (X - C (φ b)).natDegree = 1 := Polynomial.natDegree_X_sub_C (φ b)
  omega

end OMA.S_mo_152986

theorem OMA.solution : type_of% @OMA.S_mo_152986.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G R S _ _ _ σ φ f hf
    rw [← hf]
    unfold drinfeldPoly
    rw [Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro a _
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  · intro G R _ _ _ φ f hf hsep
    exact drinfeld_nodup φ f hf hsep
  · intro G K _ _ N φ hN hf
    exact drinfeld_nodup φ (X ^ N - 1) hf (Polynomial.separable_X_pow_sub_C (1 : K) hN one_ne_zero)
  · intro p hp
    constructor
    · unfold drinfeldPoly
      simp only [map_zero, sub_zero, Finset.prod_const, Finset.card_univ, ZMod.card]
    · intro hinj
      have h01 : (0 : ZMod p) = (1 : ZMod p) := hinj rfl
      have hne : (0 : ZMod p) ≠ (1 : ZMod p) := zero_ne_one
      exact hne h01
