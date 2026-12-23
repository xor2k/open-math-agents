import OMAStatements.S_mo_503658
import Mathlib.LinearAlgebra.Eigenspace.Zero

namespace OMA.Mo503658Aux

open Polynomial

private lemma reverse_X_sub_C {F : Type*} [Field F] {μ : F} (hμ : μ ≠ 0) :
    (X - C μ).reverse = C (-μ) * (X - C μ⁻¹) := by
  rw [reverse, natDegree_X_sub_C, sub_eq_add_neg, ← map_neg, reflect_add,
    reflect_one_X, reflect_C, pow_one, mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hμ]
  simp [add_comm]

private lemma reverse_pow_of_domain {F : Type*} [Field F] (p : F[X]) (m : ℕ) :
    (p ^ m).reverse = p.reverse ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, reverse, natDegree_C, reflect_C, pow_zero, mul_one]
  | succ m ih => rw [pow_succ, pow_succ, reverse_mul_of_domain, ih]

private lemma rootMultiplicity_reverse {F : Type*} [Field F] {p : F[X]} (hp : p ≠ 0)
    {μ : F} (hμ : μ ≠ 0) :
    p.reverse.rootMultiplicity μ⁻¹ = p.rootMultiplicity μ := by
  obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp μ
  set m := p.rootMultiplicity μ
  have hq_eval : q.eval μ ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have hrev_eq : p.reverse = (X - C μ⁻¹) ^ m * (C ((-μ) ^ m) * q.reverse) := by
    conv_lhs => rw [hpq]
    rw [reverse_mul_of_domain, reverse_pow_of_domain, reverse_X_sub_C hμ, mul_pow, ← map_pow]
    ring
  have hrev_ne : p.reverse ≠ 0 := mt reverse_eq_zero.mp hp
  have hqrev_eval : q.reverse.eval μ⁻¹ ≠ 0 := by
    let _ : Invertible μ := invertibleOfNonzero hμ
    have hev := eval₂_reflect_mul_pow (RingHom.id F) μ q.natDegree q le_rfl
    change q.reverse.eval μ⁻¹ * μ ^ q.natDegree = q.eval μ at hev
    intro h0
    rw [h0, zero_mul] at hev
    exact hq_eval hev.symm
  have hmul_eval : (C ((-μ) ^ m) * q.reverse).eval μ⁻¹ ≠ 0 := by
    simp [eval_mul, eval_C, hμ, hqrev_eval]
  rw [hrev_eq, rootMultiplicity_mul (by rwa [← hrev_eq]),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hmul_eval, add_zero]

private lemma maxGenEigenspace_le_of_two {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (f : Module.End F V) (μ : F)
    (h2 : f.genEigenspace μ 2 = f.eigenspace μ) :
    f.maxGenEigenspace μ ≤ f.eigenspace μ := by
  have hk : LinearMap.ker ((f - μ • 1) ^ 1) = LinearMap.ker ((f - μ • 1) ^ 2) := by
    rw [pow_one, ← Module.End.eigenspace_def, ← Module.End.genEigenspace_nat]
    simpa using h2.symm
  intro x hx
  obtain ⟨k, hkx⟩ := (f.mem_maxGenEigenspace μ x).mp hx
  rw [Module.End.eigenspace_def, ← pow_one (f - μ • 1), Module.End.ker_pow_constant hk k,
    LinearMap.mem_ker, pow_add, Module.End.mul_apply, hkx, map_zero]

end OMA.Mo503658Aux

theorem OMA.solution : type_of% @OMA.S_mo_503658.main := by
  intro F _ V _ _ _ f μ
  refine ⟨f.finrank_maxGenEigenspace_eq μ, fun k => f.finrank_genEigenspace_le μ k, ?_, ?_⟩
  · rw [← f.finrank_maxGenEigenspace_eq μ]
    have hle : f.eigenspace μ ≤ f.maxGenEigenspace μ := Module.End.eigenspace_le_maxGenEigenspace
    constructor
    · intro hfin
      have heq := Submodule.eq_of_le_of_finrank_eq hle hfin
      apply le_antisymm
      · rw [heq]
        simpa using f.genEigenspace_le_maximal μ 2
      · exact (f.genEigenspace μ).mono (show 1 ≤ 2 by norm_num)
    · intro h2
      rw [le_antisymm hle (OMA.Mo503658Aux.maxGenEigenspace_le_of_two f μ h2)]
  · intro hμ
    have hrev : f.charpoly.reverse.rootMultiplicity μ⁻¹ = f.charpoly.rootMultiplicity μ :=
      OMA.Mo503658Aux.rootMultiplicity_reverse f.charpoly_monic.ne_zero hμ
    refine ⟨hrev, ?_⟩
    intro M _ _ _ ι hι hmap P₀ P₂ hP₀ hP₂
    refine ⟨?_, Polynomial.rootMultiplicity_eq_zero hP₀, Polynomial.rootMultiplicity_eq_zero hP₂⟩
    have hrange : LinearMap.range ι ≤ f.eigenspace μ := by
      rintro _ ⟨x, rfl⟩
      rw [Module.End.mem_eigenspace_iff]
      exact hmap x
    calc Module.finrank F M
        = Module.finrank F (LinearMap.range ι) := (LinearEquiv.ofInjective ι hι).finrank_eq
      _ ≤ Module.finrank F (f.eigenspace μ) := Submodule.finrank_mono hrange
      _ ≤ f.charpoly.rootMultiplicity μ := f.finrank_eigenspace_le μ
      _ = f.charpoly.reverse.rootMultiplicity μ⁻¹ := hrev.symm
