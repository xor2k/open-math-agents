import OMAStatements.S_mo_442916

namespace OMA.Helper
open Polynomial OMA.S_mo_442916

lemma coeffH (b : ℂ) (q : P) (n : ℕ) :
    (C b * q + 2 * (X * derivative q)).coeff n = (b + 2 * n) * q.coeff n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_add, coeff_C_mul, ← map_ofNat C 2, coeff_C_mul, coeff_X_mul,
      coeff_derivative]
    push_cast; ring

lemma eig (b lam : ℂ) (p q : P) (h : H b (p, q) = lam • (p, q)) (hne : (p, q) ≠ 0) :
    ∃ n : ℕ, lam = b + 2 * n := by
  simp only [H, Prod.smul_mk, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  by_cases hq : q = 0
  · subst hq
    have hp : p ≠ 0 := by intro hp; exact hne (by simp [hp])
    simp at h1
    refine ⟨p.natDegree, ?_⟩
    have := congrArg (fun r => r.coeff p.natDegree) h1
    simp only [coeffH, coeff_smul, smul_eq_mul] at this
    have hl : p.coeff p.natDegree ≠ 0 := by simpa using hp
    exact (mul_right_cancel₀ hl this).symm
  · refine ⟨q.natDegree, ?_⟩
    have := congrArg (fun r => r.coeff q.natDegree) h2
    simp only [coeffH, coeff_smul, smul_eq_mul] at this
    have hl : q.coeff q.natDegree ≠ 0 := by simpa using hq
    exact (mul_right_cancel₀ hl this).symm

lemma half (a b : ℂ) (T : V ≃ₗ[ℂ] V) (hT : ∀ v, T (H a v) = H b (T v)) :
    ∃ n : ℕ, a = b + 2 * n := by
  have h0 : H a ((1 : P), (0 : P)) = a • ((1 : P), (0 : P)) := by
    simp [H, Polynomial.smul_eq_C_mul]
  have := hT ((1 : P), (0 : P))
  rw [h0, map_smul] at this
  rcases hpq : T ((1 : P), (0 : P)) with ⟨p, q⟩
  rw [hpq] at this
  apply eig b a p q this.symm
  rw [← hpq]
  simp

end OMA.Helper

open Polynomial OMA.S_mo_442916 OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_442916.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro hfin
    have : Module.Finite ℂ P := Module.Finite.of_surjective (LinearMap.fst ℂ P P)
      (fun p => ⟨(p, 0), rfl⟩)
    have := Module.Finite.finite_basis (Polynomial.basisMonomials ℂ)
    exact not_finite ℕ
  · intro a
    have hC2 : (C (2:ℂ) : P) = 2 := map_ofNat C 2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro x y; refine Prod.ext ?_ ?_ <;> simp [E] <;> ring
    · intro c x; refine Prod.ext ?_ ?_ <;> simp [E, Polynomial.smul_eq_C_mul] <;> ring
    · intro x y; refine Prod.ext ?_ ?_ <;> simp [F] <;> ring
    · intro c x; refine Prod.ext ?_ ?_ <;> simp [F, Polynomial.smul_eq_C_mul] <;> ring
    · intro x y; refine Prod.ext ?_ ?_ <;> simp [H] <;> ring
    · intro c x; refine Prod.ext ?_ ?_ <;> simp [H, Polynomial.smul_eq_C_mul] <;> ring
    · intro v; refine Prod.ext ?_ ?_ <;>
        simp [E, H, Polynomial.smul_eq_C_mul, derivative_mul, hC2] <;> ring
    · intro v; refine Prod.ext ?_ ?_ <;>
        simp [F, H, Polynomial.smul_eq_C_mul, derivative_mul, hC2] <;> ring
    · intro v; refine Prod.ext ?_ ?_ <;> simp [E, F, H, derivative_mul] <;> ring
    · refine ⟨((0 : P), (1 : P)), ((1 : P), (0 : P)), by simp, ?_, ?_⟩
      · simp [H, Polynomial.smul_eq_C_mul]
      · simp [H, Polynomial.smul_eq_C_mul]
  · intro a b T _ _ hH
    obtain ⟨n, hn⟩ := half a b T hH
    have hH' : ∀ w, T.symm (H b w) = H a (T.symm w) := by
      intro w
      apply T.injective
      rw [hH]; simp
    obtain ⟨m, hm⟩ := half b a T.symm hH'
    have : ((n + m : ℕ) : ℂ) = 0 := by
      push_cast
      linear_combination -(hm + hn) / 2
    have h2 : n + m = 0 := by exact_mod_cast this
    have : n = 0 := by omega
    subst this
    simpa using hn
