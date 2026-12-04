import OMAStatements.S_mo_14489

open OMA.S_mo_14489

lemma mo14489_jet_add_pow (k : Type) [Field k] (a : Plane k) (m d : ℕ)
    (h : m ≤ d) :
    jet k m (Ideal.span {a + (MvPolynomial.X 1)^d}) = jet k m (Ideal.span {a}) := by
  let A : Ideal (Plane k) := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
  have hy : (MvPolynomial.X 1 : Plane k) ∈ A := Ideal.subset_span (by simp)
  have hm : (MvPolynomial.X 1 : Plane k)^d ∈ jetIdeal k m := by
    change (MvPolynomial.X 1 : Plane k)^d ∈ A ^ m
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hy m)
  have hz : Ideal.Quotient.mk (jetIdeal k m) ((MvPolynomial.X 1 : Plane k)^d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hm
  simp [jet, Ideal.map_span, map_add, hz]

theorem OMA.solution : type_of% @OMA.S_mo_14489.main := by
  constructor
  · intro k hk
    dsimp
    constructor
    · intro m
      refine ⟨m, ?_⟩
      intro n hn
      exact mo14489_jet_add_pow k _ m (n + 1) (by omega)
    · intro m
      refine ⟨m + 1, ?_⟩
      intro n hn
      exact mo14489_jet_add_pow k _ m (n - 1) (by omega)
  · intro k hk I J hc M hM hMod L m
    obtain ⟨N, hN⟩ := hc m
    refine ⟨N, ?_⟩
    intro n hn
    have he := hN n hn
    let A := jetIdeal k m
    change Ideal.map (Ideal.Quotient.mk A) (I n) = Ideal.map (Ideal.Quotient.mk A) J at he
    have hker : Ideal.comap (Ideal.Quotient.mk A) ⊥ = A := by
      ext r
      change Ideal.Quotient.mk A r ∈ (⊥ : Ideal (Plane k ⧸ A)) ↔ r ∈ A
      rw [Ideal.mem_bot]
      exact Ideal.Quotient.eq_zero_iff_mem
    have hs : I n ⊔ A = J ⊔ A := by
      have hh := congrArg (Ideal.comap (Ideal.Quotient.mk A)) he
      simpa [Ideal.comap_map_of_surjective, Ideal.Quotient.mk_surjective, hker] using hh
    simpa [restrictRelations, Submodule.sup_smul, sup_assoc] using
      congrArg (fun B : Ideal (Plane k) => L ⊔ B • (⊤ : Submodule (Plane k) M)) hs
