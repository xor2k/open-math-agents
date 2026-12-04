import OMAStatements.S_mo_423121
open OMA.S_mo_423121

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_423121.main := by
  intro k _ n
  classical
  let A := MvPolynomial (Fin n) k
  change Module.Finite A (Derivation k A A) ∧ Module.Projective A (Derivation k A A)
  let eval : Derivation k A A →ₗ[A] (Fin n → A) :=
    { toFun := fun d i => d (X i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective eval := by
    intro d e h
    have hx (i : Fin n) : d (X i) = e (X i) := congrFun h i
    ext1 i
    exact hx i
  have hsurj : Function.Surjective eval := by
    intro f
    refine ⟨∑ i : Fin n, f i • MvPolynomial.pderiv i, ?_⟩
    funext j
    rw [map_sum, Finset.sum_apply]
    change (∑ i : Fin n, (f i • MvPolynomial.pderiv i) (X j)) = f j
    rw [Finset.sum_eq_single j]
    · simp [MvPolynomial.pderiv_X, smul_eq_mul]
    · intro i _ hij
      simp [MvPolynomial.pderiv_X, Ne.symm hij, smul_eq_mul]
    · simp
  let e := LinearEquiv.ofBijective eval ⟨hinj, hsurj⟩
  have : Module.Free A (Derivation k A A) := Module.Free.of_equiv e.symm
  exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective, inferInstance⟩
