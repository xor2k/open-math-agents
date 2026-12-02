import OMAStatements.S_mo_257424

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g h
  have hlength : Module.length R (Fin b → R) ≤
      Module.length R (Fin a → R) + Module.length R (Fin c → R) := by
    rw [Module.length_eq_add_of_exact _ _ (LinearMap.range f).subtype_injective
      g.surjective_rangeRestrict h.linearMap_rangeRestrict]
    exact add_le_add
      (Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict)
      (Module.length_le_of_injective (LinearMap.range g).subtype
        (LinearMap.range g).subtype_injective)
  have hfree (n : ℕ) : Module.length R (Fin n → R) = (n : ℕ∞) * Module.length R R := by
    simp
  simp only [hfree, ← add_mul, ← Nat.cast_add] at hlength
  exact_mod_cast (ENat.mul_le_mul_right_iff
    (Module.length_pos (R := R) (M := R)).ne' Module.length_ne_top).mp hlength
