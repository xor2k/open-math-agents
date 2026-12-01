import OMAStatements.S_mo_430920

/-- The abelian case observed by Salvatore Siciliano applies because the bracket of
two multiples of a single generator vanishes. -/
theorem OMA.solution : type_of% @OMA.S_mo_430920.main := by
  intro K L _ _ _ hdim x y
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨fun hx => hx.symm ▸ map_zero φ, fun hy =>
      φ.injective (hy.trans (map_zero φ).symm)⟩
  · intro hzero
    by_cases hx : x = 0
    · exact ⟨LieEquiv.refl, hx.trans (hzero.mp hx).symm⟩
    have hy : y ≠ 0 := fun hy => hx (hzero.mpr hy)
    have spans := (finrank_eq_one_iff_of_nonzero' x hx).mp hdim
    have bracket_zero (u v : L) : ⁅u, v⁆ = 0 := by
      obtain ⟨a, rfl⟩ := spans u
      obtain ⟨b, rfl⟩ := spans v
      simp [smul_lie, lie_smul]
    obtain ⟨c, hc⟩ := spans y
    have hc₀ : c ≠ 0 := by
      rintro rfl
      exact hy (by simpa using hc.symm)
    let e := LinearEquiv.smulOfNeZero K L c hc₀
    refine ⟨{ e with map_lie' := ?_ }, ?_⟩
    · intro u v
      change e ⁅u, v⁆ = ⁅e u, e v⁆
      simp [bracket_zero]
    · change e x = y
      exact hc
