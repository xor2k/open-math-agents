import OMAStatements.S_mo_182674

set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_182674.main := by
  intro ζ hζ
  let L := IntermediateField.adjoin ℚ {ζ}
  have hroot : ∀ n ∈ ({257} : Set ℕ), n ≠ 0 → ∃ r : ℂ, IsPrimitiveRoot r n := by
    intro n hn _
    obtain rfl := Set.mem_singleton_iff.mp hn
    exact ⟨ζ, hζ⟩
  have hadjoin : IntermediateField.adjoin ℚ
      {b : ℂ | ∃ n ∈ ({257} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} = L := by
    apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
    · intro b hb
      obtain ⟨n, hn, _, hpow⟩ := hb
      obtain rfl := Set.mem_singleton_iff.mp hn
      obtain ⟨k, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hpow
      exact pow_mem (IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)) k
    · intro b hb
      obtain rfl := Set.mem_singleton_iff.mp hb
      exact IntermediateField.subset_adjoin ℚ _ ⟨257, Set.mem_singleton 257, by decide, hζ.pow_eq_one⟩
  have : IsCyclotomicExtension {257} ℚ L := hadjoin ▸
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot {257} ℚ ℂ hroot
  let e : (L ≃ₐ[ℚ] L) ≃* (ZMod 257)ˣ :=
    IsCyclotomicExtension.autEquivPow L
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 257))
  have hp : Nat.Prime 257 := by decide
  refine ⟨e.isCyclic.mpr (ZMod.isCyclic_units_prime hp), ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime hp]
