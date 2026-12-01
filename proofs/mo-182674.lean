import OMAStatements.S_mo_182674

theorem OMA.solution : type_of% @OMA.S_mo_182674.main := by
  intro ζ hζ
  let K := IntermediateField.adjoin ℚ {ζ}
  have hζint : IsIntegral ℚ ζ := (hζ.isIntegral (by decide)).tower_top
  let : IsCyclotomicExtension {257} ℚ K := by
    change IsCyclotomicExtension {257} ℚ K.toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζint.isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  let : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  let e : (K ≃ₐ[ℚ] K) ≃* (ZMod 257)ˣ :=
    IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat (by decide))
  exact ⟨isCyclic_of_injective e.toMonoidHom e.injective,
    (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_eq_fintype_card, ZMod.card_units])⟩
