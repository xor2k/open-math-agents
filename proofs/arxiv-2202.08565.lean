import OMAStatements.S_arxiv_2202_08565

open MvPolynomial OMA.S_arxiv_2202_08565

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08565.main := by
  intro K _ _ _ n d _ _ t
  have h₁ : (homogeneousSubmodule (VeroneseVariables n d) K 1).map
      (substitution K n d).toLinearMap = homogeneousSubmodule (Fin (n + 1)) K d := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
      homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single,
      ← Set.range_comp]
    congr 1
    ext p
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.val, a.property, by simp [substitution, single_eq_monomial]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, by simp [substitution, single_eq_monomial]⟩
  calc
    _ = ((homogeneousSubmodule (VeroneseVariables n d) K 1).map
        (substitution K n d).toLinearMap) ^ t := by
      rw [← Submodule.map_pow, homogeneousSubmodule_one_pow]
    _ = (homogeneousSubmodule (Fin (n + 1)) K d) ^ t := by rw [h₁]
    _ = _ := by
      rw [← homogeneousSubmodule_one_pow (σ := Fin (n + 1)) K d, ← pow_mul,
        homogeneousSubmodule_one_pow, Nat.mul_comm d t]
