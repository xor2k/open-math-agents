import OMAStatements.S_mo_132232

open Polynomial

namespace OMA.Proof_mo_132232

private lemma cycloEnd_comp {R : Type*} [CommRing R] (m n : ℕ) (f : Polynomial R) :
    OMA.S_mo_132232.cycloEnd R m (OMA.S_mo_132232.cycloEnd R n f) =
    OMA.S_mo_132232.cycloEnd R (m * n) f := by
  have h : (OMA.S_mo_132232.cycloEnd R m).comp (OMA.S_mo_132232.cycloEnd R n) =
      OMA.S_mo_132232.cycloEnd R (m * n) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, OMA.S_mo_132232.cycloEnd,
      aeval_X, map_sub, map_pow, map_add, map_one]
    rw [add_sub_cancel, ← pow_mul]
  exact congrArg (fun φ => φ f) h

private lemma diffOp_cycloEnd {R : Type*} [CommRing R] (m : ℕ) (f : Polynomial R) :
    OMA.S_mo_132232.diffOp R (OMA.S_mo_132232.cycloEnd R m f) =
    (m : Polynomial R) * OMA.S_mo_132232.cycloEnd R m (OMA.S_mo_132232.diffOp R f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    calc OMA.S_mo_132232.diffOp R (OMA.S_mo_132232.cycloEnd R m (f + g))
        = OMA.S_mo_132232.diffOp R (OMA.S_mo_132232.cycloEnd R m f) +
          OMA.S_mo_132232.diffOp R (OMA.S_mo_132232.cycloEnd R m g) := by
          simp only [OMA.S_mo_132232.diffOp, map_add, mul_add]
      _ = (m : Polynomial R) * OMA.S_mo_132232.cycloEnd R m (OMA.S_mo_132232.diffOp R f) +
          (m : Polynomial R) * OMA.S_mo_132232.cycloEnd R m (OMA.S_mo_132232.diffOp R g) := by
          rw [hf, hg]
      _ = (m : Polynomial R) * OMA.S_mo_132232.cycloEnd R m (OMA.S_mo_132232.diffOp R (f + g)) := by
          simp only [OMA.S_mo_132232.diffOp, map_add, mul_add]
  | monomial k c =>
    have hL : OMA.S_mo_132232.cycloEnd R m (monomial k c) = C c * ((1 + X) ^ m - 1) ^ k := by
      simp [OMA.S_mo_132232.cycloEnd]
    have hR : OMA.S_mo_132232.diffOp R (monomial k c) =
        (1 + X) * (C c * ((k : Polynomial R) * X ^ (k - 1))) := by
      rw [OMA.S_mo_132232.diffOp, derivative_monomial, ← C_mul_X_pow_eq_monomial,
          map_mul, map_natCast]
      ring
    rw [hL, hR]
    simp only [OMA.S_mo_132232.diffOp, OMA.S_mo_132232.cycloEnd, map_mul, map_add, map_one,
      map_pow, aeval_X, aeval_C, Polynomial.algebraMap_eq]
    rw [map_natCast]
    by_cases hk : k = 0
    · subst hk
      rw [pow_zero, mul_one, derivative_C, mul_zero]
      simp only [Nat.cast_zero, zero_mul, mul_zero]
    · by_cases hm : m = 0
      · subst hm; simp [zero_pow hk]
      · have hder_base : derivative ((1 + X : Polynomial R) ^ m - 1) =
            (m : Polynomial R) * (1 + X) ^ (m - 1) := by
          rw [derivative_sub, derivative_one, sub_zero, derivative_pow,
              derivative_add, derivative_one, derivative_X, zero_add, mul_one,
              map_natCast]
        have hpow_mul : (1 + X : Polynomial R) * (1 + X) ^ (m - 1) = (1 + X) ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
        rw [derivative_C_mul, derivative_pow, hder_base, add_sub_cancel]
        calc (1 + X : Polynomial R) *
            (C c * (↑k * ((1 + X) ^ m - 1) ^ (k - 1) * (↑m * (1 + X) ^ (m - 1))))
            = (↑m : Polynomial R) * (((1 + X) * (1 + X) ^ (m - 1)) *
                (C c * (↑k * ((1 + X) ^ m - 1) ^ (k - 1)))) := by ring
          _ = (↑m : Polynomial R) * ((1 + X) ^ m *
                (C c * (↑k * ((1 + X) ^ m - 1) ^ (k - 1)))) := by rw [hpow_mul]

end OMA.Proof_mo_132232

theorem OMA.solution : type_of% @OMA.S_mo_132232.main := by
  intro R _ p a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f
    rw [OMA.Proof_mo_132232.cycloEnd_comp, OMA.Proof_mo_132232.cycloEnd_comp, Nat.mul_comm]
  · intro f g
    simp only [OMA.S_mo_132232.diffOp, derivative_mul]
    ring
  · exact OMA.Proof_mo_132232.diffOp_cycloEnd p
  · exact OMA.Proof_mo_132232.diffOp_cycloEnd a
  · intro M1 M2 _ _ φ1 N1 φ2 N2 h1 h2 x y
    rw [h1 x, h2 y]
    simp only [← Nat.cast_smul_eq_nsmul ℤ p, TensorProduct.smul_tmul',
               TensorProduct.tmul_smul, smul_add]
