import OMAStatements.S_mo_176634
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_176634 MvPolynomial

theorem key (k : Type) [Field k] (n : ℕ)
    (I J : Ideal (MvPolynomial (Fin (n + 1)) k)) (hI : IsHomogIdeal I) (hJ : IsHomogIdeal J) (t : ℕ) :
    hilbertFn (I ⊓ J) t + hilbertFn (I ⊔ J) t = hilbertFn I t + hilbertFn J t := by
  set V := homogeneousSubmodule (Fin (n+1)) k t with hV
  have : Module.Finite k V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (σ := Fin (n+1)) (R := k) t)
  have hsup : (((I ⊔ J).restrictScalars k).comap V.subtype) =
      ((I.restrictScalars k).comap V.subtype) ⊔ ((J.restrictScalars k).comap V.subtype) := by
    apply le_antisymm
    · intro x hx
      have hx' : (x : MvPolynomial (Fin (n+1)) k) ∈ I ⊔ J := hx
      obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp hx'
      have hxh : homogeneousComponent t (x : MvPolynomial (Fin (n+1)) k) = x := by
        rw [homogeneousComponent_of_mem x.2]; simp
      have e : (x : MvPolynomial (Fin (n+1)) k) = homogeneousComponent t i + homogeneousComponent t j := by
        conv_lhs => rw [← hxh, ← hij]
        simp
      have h1 : homogeneousComponent t i ∈ V := homogeneousComponent_mem t i
      have h2 : homogeneousComponent t j ∈ V := homogeneousComponent_mem t j
      have : x = (⟨_, h1⟩ : V) + ⟨_, h2⟩ := Subtype.ext e
      rw [this]
      exact Submodule.add_mem_sup (hI i hi t) (hJ j hj t)
    · apply sup_le
      · intro x hx
        exact (Ideal.mem_sup_left hx : _)
      · intro x hx
        exact (Ideal.mem_sup_right hx : _)
  have hinf : (((I ⊓ J).restrictScalars k).comap V.subtype) =
      ((I.restrictScalars k).comap V.subtype) ⊓ ((J.restrictScalars k).comap V.subtype) := by
    ext x; simp
  unfold hilbertFn
  rw [← hV, hsup, hinf]
  have a := Submodule.finrank_quotient_add_finrank (((I.restrictScalars k).comap V.subtype) ⊓ ((J.restrictScalars k).comap V.subtype))
  have b := Submodule.finrank_quotient_add_finrank (((I.restrictScalars k).comap V.subtype) ⊔ ((J.restrictScalars k).comap V.subtype))
  have c := Submodule.finrank_quotient_add_finrank ((I.restrictScalars k).comap V.subtype)
  have d := Submodule.finrank_quotient_add_finrank ((J.restrictScalars k).comap V.subtype)
  have e := Submodule.finrank_sup_add_finrank_inf_eq ((I.restrictScalars k).comap V.subtype) ((J.restrictScalars k).comap V.subtype)
  omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_176634.main := by
  intro k _ n I J hI hJ
  refine ⟨OMA_Helpers.key k n I J hI hJ, ?_⟩
  intro P Q R S hP hQ hR hS
  have h := OMA_Helpers.key k n I J hI hJ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hP.and (hQ.and (hR.and hS)))
  have : P + Q - (R + S) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m + N : ℕ) : ℚ))
    · intro a b hab
      simpa using hab
    · intro m
      obtain ⟨h1, h2, h3, h4⟩ := hN (m + N) (by omega)
      have h5 : ((OMA.S_mo_176634.hilbertFn (I ⊓ J) (m + N) + OMA.S_mo_176634.hilbertFn (I ⊔ J) (m + N) : ℕ) : ℚ) = ((OMA.S_mo_176634.hilbertFn I (m + N) + OMA.S_mo_176634.hilbertFn J (m + N) : ℕ) : ℚ) := by
        rw [h (m + N)]
      push_cast at h5
      show Polynomial.IsRoot _ _
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add]
      rw [h1, h2, h3, h4]
      linarith
  exact sub_eq_zero.mp this
