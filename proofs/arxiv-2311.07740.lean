import OMAStatements.S_arxiv_2311_07740

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_07740.main := by
  intro F _ _ _ E _ n₁ n₂ hn₁ _ P _
  let a := n₁ / Nat.gcd n₁ n₂
  let b := n₂ / Nat.gcd n₁ n₂
  let f := WeierstrassCurve.Affine.Point.baseChange (W' := E.toAffine) F (AlgebraicClosure F)
  change b • P ∈ Set.range f → a • P ∈ Set.range f → P ∈ Set.range f
  rintro ⟨Q₂, h₂⟩ ⟨Q₁, h₁⟩
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left n₂ hn₁)
  -- The two multiples generate the cyclic subgroup of P by Bézout's identity.
  -- adapted from `dvd_of_pow_mem` in proofs/Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H1.lean
  have hbez := Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨Nat.gcdA a b • Q₁ + Nat.gcdB a b • Q₂, ?_⟩
  rw [map_add, map_zsmul, map_zsmul, h₁, h₂, ← natCast_zsmul P a, ← natCast_zsmul P b,
    smul_smul, smul_smul, mul_comm (Nat.gcdA a b), mul_comm (Nat.gcdB a b), ← add_smul,
    ← hbez, one_smul]
