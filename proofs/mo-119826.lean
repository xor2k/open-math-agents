import OMAStatements.S_mo_119826

open OMA.S_mo_119826

namespace OMA.P119826

variable {F : Type} [Field F] {c₁ c₂ c₃ : F}

theorem coe_eq_smul (r : F) : (r : QuaternionAlgebra F c₁ c₂ c₃) = r • (1 : QuaternionAlgebra F c₁ c₂ c₃) := by
  rw [← QuaternionAlgebra.coe_mul_eq_smul, mul_one]

theorem quad (x : QuaternionAlgebra F c₁ c₂ c₃) :
    ∃ t n : F, x * x = t • x - n • (1 : QuaternionAlgebra F c₁ c₂ c₃) := by
  obtain ⟨n, hn0⟩ : ∃ n : F, n = (x * star x).re := ⟨_, rfl⟩
  have hs : star x = ((2 * x.re + c₂ * x.imI : F) : QuaternionAlgebra F c₁ c₂ c₃) - x := by
    rw [← QuaternionAlgebra.self_add_star' x]
    abel
  have h2 := QuaternionAlgebra.mul_star_eq_coe x
  rw [← hn0, hs, mul_sub, QuaternionAlgebra.mul_coe_eq_smul, coe_eq_smul] at h2
  refine ⟨2 * x.re + c₂ * x.imI, n, ?_⟩
  rw [← h2, sub_sub_cancel]

theorem span_part (x : QuaternionAlgebra F c₁ c₂ c₃) :
    ∀ y ∈ Algebra.adjoin F {x}, y ∈ Submodule.span F {(1 : QuaternionAlgebra F c₁ c₂ c₃), x} := by
  obtain ⟨t, n, hq⟩ := quad x
  have h1 : (1 : QuaternionAlgebra F c₁ c₂ c₃) ∈ Submodule.span F {(1 : QuaternionAlgebra F c₁ c₂ c₃), x} :=
    Submodule.subset_span (by simp)
  have hx : x ∈ Submodule.span F {(1 : QuaternionAlgebra F c₁ c₂ c₃), x} :=
    Submodule.subset_span (by simp)
  have hpow : ∀ k : ℕ, x ^ k ∈ Submodule.span F {(1 : QuaternionAlgebra F c₁ c₂ c₃), x} := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact h1
    | succ k ih =>
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 ih
      rw [pow_succ, ← hab, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx)
        (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ h1)))
  intro y hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hy
  rw [Polynomial.aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hpow i)

theorem indep_part (x : QuaternionAlgebra F c₁ c₂ c₃)
    (hx : ¬ ∃ r : F, (r : QuaternionAlgebra F c₁ c₂ c₃) = x) :
    LinearIndependent F ![(1 : QuaternionAlgebra F c₁ c₂ c₃), x] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero, ← coe_eq_smul] at h
    have hs : s = 0 := by
      have := congrArg QuaternionAlgebra.re h
      simpa using this
    exact ⟨hs, rfl⟩
  · exfalso
    apply hx
    refine ⟨-(s / t), ?_⟩
    have htx : t • x = -(s • (1 : QuaternionAlgebra F c₁ c₂ c₃)) := eq_neg_of_add_eq_zero_right h
    have hx' : x = t⁻¹ • (t • x) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [hx', htx, smul_neg, smul_smul, coe_eq_smul, neg_smul, div_eq_inv_mul]

end OMA.P119826

theorem OMA.solution : type_of% @OMA.S_mo_119826.main := fun F _ c₁ c₂ c₃ x =>
  ⟨OMA.P119826.quad x, OMA.P119826.span_part x, OMA.P119826.indep_part x⟩
