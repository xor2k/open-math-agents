import OMAStatements.S_mo_143633
open OMA.S_mo_143633
open AlgebraicGeometry CategoryTheory

lemma mo143633_not_finite_type : ¬ Algebra.FiniteType ℚ (ℕ → ℚ) := by
  intro h
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  have hc : Countable (MvPolynomial (Fin n) ℚ) := by
    unfold MvPolynomial
    exact AddMonoidAlgebra.coeff_injective.countable
  have hcount : Countable (ℕ → ℚ) := hf.countable
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ℕ → ℚ)
  let d : ℕ → ℚ := fun j => Function.invFun e j j + 1
  have hd := congrFun (Function.leftInverse_invFun he d) (e d)
  change Function.invFun e (e d) (e d) = Function.invFun e (e d) (e d) + 1 at hd
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143633.main) := by
  intro h
  obtain ⟨Y, g, hg, i, hi, he⟩ :=
    h ℚ (ℕ → ℚ) (fun M _ _ _ => Module.Finite.exists_fin' (ℕ → ℚ) M)
  have : LocallyOfFiniteType g := hg
  have : IsImmersion i := hi
  have hl : LocallyOfFiniteType (i ≫ g) := inferInstance
  rw [he] at hl
  have hf : RingHom.FiniteType (algebraMap ℚ (ℕ → ℚ)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (Q := @RingHom.FiniteType)).mp hl
  exact mo143633_not_finite_type (RingHom.finiteType_algebraMap.mp hf)
