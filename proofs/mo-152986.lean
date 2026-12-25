import OMAStatements.S_mo_152986

namespace OMA.S_mo_152986.SolK

open Polynomial OMA.S_mo_152986

theorem inj {G R : Type*} [Fintype G] [CommRing R] [Nontrivial R]
    (φ : G → R) (f : Polynomial R) (h : drinfeldPoly φ = f) (hs : f.Separable) :
    Function.Injective φ := by
  classical
  intro a b hab
  by_contra hne
  have hsq := hs.squarefree
  apply not_isUnit_X_sub_C (φ a)
  apply hsq
  rw [← h, drinfeldPoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ b⟩),
    hab, ← mul_assoc]
  exact dvd_mul_right _ _

end OMA.S_mo_152986.SolK

open OMA.S_mo_152986.SolK Polynomial OMA.S_mo_152986 in
theorem OMA.solution : type_of% @OMA.S_mo_152986.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G R S _ _ _ σ φ f h
    subst h
    simp [drinfeldPoly, Polynomial.map_prod]
  · intro G R _ _ _ φ f h hs
    exact inj φ f h hs
  · intro G K _ _ N φ hN h
    refine inj φ _ h ?_
    have := separable_X_pow_sub_C (1 : K) hN one_ne_zero
    simpa using this
  · intro p hp
    constructor
    · simp [drinfeldPoly, Finset.prod_const, ZMod.card]
    · intro h
      exact zero_ne_one (h (a₁ := 0) (a₂ := 1) rfl)
