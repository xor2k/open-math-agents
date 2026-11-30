import OMAStatements.S_mo_322495
import Mathlib

namespace OMA.P_mo_322495

open OMA.S_mo_322495

lemma fst_eq_zero_of_eps_mul {a : DualNumber ℂ} (h : DualNumber.eps * a = 0) :
    TrivSqZeroExt.fst a = 0 := by
  have := congrArg TrivSqZeroExt.snd h
  simpa [TrivSqZeroExt.snd_mul] using this

lemma toA_eq_zero (A : Type) [CommRing A] [Algebra ℂ A] {a : DualNumber ℂ}
    (h : DualNumber.eps * a = 0) : toA A a = 0 := by
  simp [toA, fst_eq_zero_of_eps_mul h]

lemma not_flat (A : Type) [CommRing A] [Algebra ℂ A] (M' : Type) [AddCommGroup M']
    [Module A M'] (m : M') (hm : m ≠ 0) :
    ¬ @Module.Flat (DualNumber ℂ) M' _ _ (Module.compHom M' (toA A)) := by
  letI : Module (DualNumber ℂ) M' := Module.compHom M' (toA A)
  intro hF
  have hsmul : ∀ (d : DualNumber ℂ) (y : M'), d • y = toA A d • y := fun _ _ => rfl
  have hrel : ∑ i : Fin 1, (![DualNumber.eps] i : DualNumber ℂ) • (![m] i) = 0 := by
    simp [hsmul, toA]
  obtain ⟨k, a, y, hx, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  apply hm
  have h0 := hx 0
  simp only [Matrix.cons_val_fin_one] at h0
  rw [h0]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := ha j
  simp only [Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one,
    Finset.sum_singleton] at hj
  rw [hsmul, toA_eq_zero A hj, zero_smul]

end OMA.P_mo_322495

theorem OMA.solution : type_of% @OMA.S_mo_322495.main := by
  intro h
  haveI : Algebra.Smooth ℂ (MvPolynomial (Fin 2) ℂ) := {}
  have hdim : ringKrullDim (MvPolynomial (Fin 2) ℂ) = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  set A := MvPolynomial (Fin 2) ℂ
  have hex : Function.Exact (LinearMap.inl A A A) (LinearMap.snd A A A) := by
    intro y
    constructor
    · intro hy
      exact ⟨y.1, Prod.ext rfl hy.symm⟩
    · rintro ⟨x, rfl⟩
      rfl
  exact OMA.P_mo_322495.not_flat A (A × A) ((0 : A), (1 : A)) (by simp)
    (h A hdim A (A × A) (Module.Finite.self A) (LinearMap.inl A A A) (LinearMap.snd A A A)
      LinearMap.inl_injective LinearMap.snd_surjective hex)
